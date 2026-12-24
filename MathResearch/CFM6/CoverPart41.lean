module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2LRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 9) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 11) true)
                  (Tree.witness (43 / 64) false))
                (Tree.witness (-192 / 35) true)))
            (Tree.witness (-24 / 13) false)))
        (Tree.witness (-64 / 35) false))
      (Tree.witness (-32 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-6) true)
              (Tree.witness (121 / 192) false))
            (Tree.witness (-64 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (39 / 64) false)
                (Tree.split
                  (Tree.witness (-192 / 29) true)
                  (Tree.witness (121 / 192) false)))
              (Tree.witness (115 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 64) false)
                (Tree.witness (-8) true))
              (Tree.witness (59 / 96) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (39 / 64) false)
                (Tree.witness (-192 / 101) false))
              (Tree.witness (113 / 192) false))
            (Tree.split
              (Tree.witness (-96 / 53) false)
              (Tree.witness (7 / 12) false)))
          (Tree.split
            (Tree.witness (59 / 96) false)
            (Tree.split
              (Tree.witness (-64 / 33) false)
              (Tree.witness (107 / 192) false)))))
      (Tree.split
        (Tree.witness (-192 / 23) true)
        (Tree.split
          (Tree.witness (-48 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 29) true)
                  (Tree.witness (-192 / 95) false))
                (Tree.witness (-192 / 29) true))
              (Tree.split
                (Tree.witness (61 / 96) false)
                (Tree.witness (-8) true)))
            (Tree.witness (-192 / 89) false))))))

private theorem cover2LRRRLLLL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover2LRRRLLLLTree (by decide +kernel)

private def cover2LRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 95) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 5) true)
                    (Tree.witness (-1) true))
                  (Tree.witness (-64 / 31) false))
                (Tree.witness (-192 / 95) false))
              (Tree.split
                (Tree.witness (59 / 96) false)
                (Tree.split
                  (Tree.witness (-96 / 7) true)
                  (Tree.split
                    (Tree.witness (-64 / 31) false)
                    (Tree.witness (29 / 48) false)))))
            (Tree.split
              (Tree.witness (-96 / 95) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 3) true)
                    (Tree.witness (-1) true))
                  (Tree.split
                    (Tree.witness (-192 / 7) true)
                    (Tree.witness (-1) true)))
                (Tree.witness (-32) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 13) false)
              (Tree.split
                (Tree.witness (19 / 32) false)
                (Tree.witness (-64 / 33) false)))
            (Tree.split
              (Tree.witness (-48 / 25) false)
              (Tree.witness (-32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 33) false)
              (Tree.split
                (Tree.witness (109 / 192) false)
                (Tree.witness (-192 / 95) false)))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48) true)
                    (Tree.witness (-1) true))
                  (Tree.witness (113 / 192) false))
                (Tree.witness (-192 / 91) false))))))
      (Tree.witness (-192 / 11) true)))

private theorem cover2LRRRLLLR : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover2LRRRLLLRTree (by decide +kernel)


private theorem cover2LRRRLLL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2LRRRLLLL) (hr.symm ▸ cover2LRRRLLLR)

private def cover2LRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-16 / 3) true))
            (Tree.witness (133 / 192) false))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (163 / 192) false)
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 53) false)
            (Tree.witness (121 / 192) false))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (43 / 64) false)
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 5) true)
        (Tree.split
          (Tree.witness (57 / 64) false)
          (Tree.witness (-192 / 25) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 29) true)
                (Tree.witness (-192 / 97) false))
              (Tree.witness (-192 / 29) true)))
          (Tree.witness (-192 / 95) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 8) false)
                (Tree.witness (-96 / 49) false))
              (Tree.witness (167 / 192) false))
            (Tree.witness (3 / 4) false))
          (Tree.witness (-192 / 91) false)))))

private theorem cover2LRRRLLRLL : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover2LRRRLLRLLTree (by decide +kernel)

private def cover2LRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (59 / 96) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 13) true)
                (Tree.witness (127 / 192) false))
              (Tree.witness (-192 / 29) true))
            (Tree.split
              (Tree.witness (19 / 96) true)
              (Tree.witness (-96 / 11) true)))
          (Tree.split
            (Tree.witness (-8) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-8) true)
                  (Tree.witness (37 / 192) true))
                (Tree.witness (19 / 32) false))
              (Tree.witness (-8) true))))
        (Tree.split
          (Tree.witness (45 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (125 / 192) false)
              (Tree.witness (-192 / 25) true))
            (Tree.split
              (Tree.witness (53 / 96) false)
              (Tree.witness (-48 / 5) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 8) false)
              (Tree.witness (151 / 192) false))
            (Tree.witness (67 / 96) false))
          (Tree.split
            (Tree.witness (-32 / 15) false)
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.witness (-16 / 7) false))))
        (Tree.split
          (Tree.witness (21 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 96) false)
              (Tree.witness (-192 / 85) false))
            (Tree.witness (119 / 192) false))))))

private theorem cover2LRRRLLRLR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2LRRRLLRLRTree (by decide +kernel)


private theorem cover2LRRRLLRL : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRRRLLRLL) (hr.symm ▸ cover2LRRRLLRLR)

private def cover2LRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.witness (-192 / 89) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 91) true)
        (Tree.witness (-24 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 89) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 7) true)
                  (Tree.split
                    (Tree.witness (-192 / 91) false)
                    (Tree.witness (-64 / 59) true)))
                (Tree.witness (-16 / 7) false)))
            (Tree.witness (-48 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 175) true)
              (Tree.split
                (Tree.witness (19 / 32) false)
                (Tree.witness (-192 / 17) true)))
            (Tree.witness (-12 / 11) true)))
        (Tree.split
          (Tree.witness (-192 / 89) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 11) true)
              (Tree.split
                (Tree.witness (103 / 192) false)
                (Tree.witness (-96 / 43) false)))
            (Tree.witness (-64 / 59) true))))))

private theorem cover2LRRRLLRR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover2LRRRLLRRTree (by decide +kernel)


private theorem cover2LRRRLLR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2LRRRLLRL) (hr.symm ▸ cover2LRRRLLRR)


private theorem cover2LRRRLL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2LRRRLLL) (hr.symm ▸ cover2LRRRLLR)

private def cover2LRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (119 / 192) false)
              (Tree.witness (-64 / 35) false))
            (Tree.witness (19 / 32) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 107) false)
                (Tree.witness (109 / 192) false))
              (Tree.witness (-64 / 35) false))
            (Tree.split
              (Tree.witness (39 / 64) false)
              (Tree.witness (-192 / 101) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 64) true)
                      (Tree.witness (119 / 192) false))
                    (Tree.witness (-192 / 97) false))
                  (Tree.witness (-8) true)))
              (Tree.witness (-192 / 95) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 23) false)
                (Tree.split
                  (Tree.witness (19 / 32) false)
                  (Tree.witness (-192 / 85) false)))
              (Tree.witness (-96 / 47) false)))
          (Tree.witness (-192 / 91) false))))
    (Tree.witness (-96 / 47) false))

private theorem cover2LRRRLRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover2LRRRLRLTree (by decide +kernel)

private def cover2LRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 17) false)
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.split
                  (Tree.witness (59 / 96) false)
                  (Tree.witness (79 / 96) false)))
              (Tree.witness (-192 / 95) false)))
          (Tree.witness (-64 / 31) false)))
      (Tree.split
        (Tree.witness (9 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (115 / 192) false)
                  (Tree.witness (-64 / 29) false))
                (Tree.witness (5 / 8) false))
              (Tree.witness (-192 / 91) false))
            (Tree.split
              (Tree.witness (5 / 8) false)
              (Tree.split
                (Tree.witness (-192 / 91) false)
                (Tree.witness (35 / 64) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 23) false)
                (Tree.split
                  (Tree.witness (107 / 192) false)
                  (Tree.witness (-64 / 29) false)))
              (Tree.witness (-64 / 31) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 16) false)
                  (Tree.witness (-24 / 11) false))
                (Tree.witness (37 / 64) false))
              (Tree.witness (-32 / 15) false))))))
    (Tree.split
      (Tree.witness (-24 / 23) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (-32 / 15) false))))

private theorem cover2LRRRLRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover2LRRRLRRTree (by decide +kernel)


private theorem cover2LRRRLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2LRRRLRL) (hr.symm ▸ cover2LRRRLRR)


private theorem cover2LRRRL : Exterior true false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2LRRRLL) (hr.symm ▸ cover2LRRRLR)

private def cover2LRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 17) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 3) true)
          (Tree.witness (161 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.split
                (Tree.witness (23 / 32) false)
                (Tree.witness (-32 / 3) true))))
          (Tree.witness (19 / 24) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 3) true)
          (Tree.witness (85 / 96) false))
        (Tree.witness (-192 / 13) true))))

private theorem cover2LRRRRL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover2LRRRRLTree (by decide +kernel)

private def cover2LRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 23) true)
          (Tree.split
            (Tree.witness (-96 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 49) false)
                  (Tree.split
                    (Tree.witness (61 / 64) false)
                    (Tree.witness (-192 / 89) false)))
                (Tree.witness (-96 / 43) false))
              (Tree.witness (-64 / 31) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 7) true)
            (Tree.witness (175 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-12) true))
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 12) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (27 / 32) false)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (27 / 32) false)))
                  (Tree.witness (-121 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 89) false)
                  (Tree.witness (91 / 96) false))
                (Tree.witness (-64 / 27) false))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.witness (-25 / 48) true))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-25 / 48) true)))
              (Tree.witness (-50000000 / 18699419) false))))
        (Tree.split
          (Tree.witness (-192 / 13) true)
          (Tree.split
            (Tree.witness (-192 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 3) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-113 / 192) true))
              (Tree.witness (-192 / 71) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 91) false)
        (Tree.split
          (Tree.witness (-64 / 5) true)
          (Tree.split
            (Tree.witness (-96 / 7) true)
            (Tree.witness (-64 / 29) false))))
      (Tree.witness (-192 / 11) true)))

private theorem cover2LRRRRRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover2LRRRRRLTree (by decide +kernel)

private def cover2LRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (179 / 192) false)
              (Tree.witness (-32 / 3) true))
            (Tree.witness (-96 / 43) false))
          (Tree.split
            (Tree.witness (7 / 8) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.witness (7 / 8) false))
              (Tree.witness (-96 / 41) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 47) false)
                (Tree.witness (89 / 96) false))
              (Tree.witness (-96 / 41) false))
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (89 / 96) false)
                  (Tree.witness (-24 / 11) false))
                (Tree.witness (7 / 8) false))
              (Tree.split
                (Tree.witness (-96 / 43) false)
                (Tree.witness (79 / 96) false)))
            (Tree.witness (-64 / 29) false))))
      (Tree.split
        (Tree.witness (55 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 48) false)
            (Tree.split
              (Tree.witness (59 / 64) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (79 / 96) false))))
          (Tree.witness (7 / 8) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 77) false)
                (Tree.witness (149 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (71 / 96) false)
                  (Tree.witness (-32 / 13) false))
                (Tree.witness (143 / 192) false)))
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.witness (139 / 192) false)
            (Tree.witness (-50000000 / 18699419) false)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (-192 / 77) false)
                (Tree.witness (35 / 48) false)))
            (Tree.witness (-50000000 / 18699419) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.witness (71 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.witness (51 / 64) false)
            (Tree.witness (-50000000 / 18699419) false))
          (Tree.split
            (Tree.witness (35 / 48) false)
            (Tree.witness (-96 / 35) false))))))

private theorem cover2LRRRRRRL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover2LRRRRRRLTree (by decide +kernel)

private def cover2LRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) false)
      (Tree.split
        (Tree.witness (175 / 192) false)
        (Tree.split
          (Tree.witness (-12 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (-50000000 / 18699419) false)))))
    (Tree.witness (-50000000 / 18699419) false))

private theorem cover2LRRRRRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover2LRRRRRRRTree (by decide +kernel)


private theorem cover2LRRRRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2LRRRRRRL) (hr.symm ▸ cover2LRRRRRRR)


private theorem cover2LRRRRR : Exterior true false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2LRRRRRL) (hr.symm ▸ cover2LRRRRRR)


private theorem cover2LRRRR : Exterior true false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2LRRRRL) (hr.symm ▸ cover2LRRRRR)


private theorem cover2LRRR : Exterior true false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover2LRRRL) (hr.symm ▸ cover2LRRRR)

public theorem cover2LRRR_checked : Exterior true false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover2LRRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-8 / 3) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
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
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRLTree : Tree :=
  (Tree.split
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
        (Tree.witness (-8 / 3) true)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-51 / 128), (-203 / 512), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-51 / 128), (-203 / 512), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-8 / 3) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-8 / 3) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (1 / 2), (257 / 512), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (1 / 2), (257 / 512), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRRRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-29 / 48) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-8 / 3) true)
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-8 / 3) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-8 / 3) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (15679283 / 100000000) false))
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
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-8 / 3) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (1 / 2), (257 / 512), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-51 / 128), (-203 / 512), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-8 / 3) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-8 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLLTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLLTree : Tree :=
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
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-8 / 3) true)
                      (Tree.witness (15679283 / 100000000) false)))))))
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
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLLTree : Tree :=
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
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (1 / 2), (257 / 512), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (1 / 2), (257 / 512), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (-8 / 3) true)))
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
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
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
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (143 / 256), (287 / 512), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (143 / 256), (287 / 512), (31 / 128), (63 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLRRTree : Tree :=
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
          (Tree.witness (-8 / 3) true))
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
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (287 / 512), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (287 / 512), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (143 / 256), (287 / 512), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (287 / 512), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (1 / 2), (257 / 512), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (257 / 512), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRRTree : Tree :=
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRLLTree : Tree :=
  (Tree.split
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
            (Tree.witness (-8 / 3) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (25000000 / 5300587) true)))))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (-8 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRLRTree : Tree :=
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
            (Tree.witness (-8 / 3) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-8 / 3) true)
    (Tree.split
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-8 / 3) true))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-8 / 3) true))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-8 / 3) true)
            (Tree.witness (-29 / 48) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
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
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-8 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (287 / 512), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (287 / 512), (31 / 128), (63 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-29 / 48) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))))))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-8 / 3) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-8 / 3) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (287 / 512), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (287 / 512), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (259 / 512), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (259 / 512), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (259 / 512), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (259 / 512), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRRTree : Tree :=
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-29 / 48) true)))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRLTree : Tree :=
  (Tree.split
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
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRRLTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-8 / 3) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-8 / 3) true)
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
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-8 / 3) true))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (15679283 / 100000000) false))))
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true)))))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRRRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-8 / 3) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (-8 / 3) true)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-29 / 48) true)))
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
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRLRLRR
private def cover5LLRRRRRRRRRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (-11 / 32) true))))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (19 / 192) false))
              (Tree.witness (-21 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-5 / 16) true)
                          (Tree.split
                            (Tree.witness (-21 / 64) true)
                            (Tree.witness (64 / 15) true)))
                        (Tree.witness (-67 / 192) true))))
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.witness (19 / 192) false)
                        (Tree.witness (-65 / 192) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 47) true)
                          (Tree.witness (-131 / 192) true))
                        (Tree.witness (-67 / 192) true))
                      (Tree.split
                        (Tree.witness (5 / 48) false)
                        (Tree.witness (-65 / 192) true))))
                  (Tree.witness (96 / 23) true)))
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-59 / 192) true)
                          (Tree.witness (5 / 48) false))
                        (Tree.witness (-65 / 192) true))
                      (Tree.split
                        (Tree.witness (5 / 48) false)
                        (Tree.witness (-1 / 3) true))))
                  (Tree.witness (96 / 23) true))
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.split
                    (Tree.witness (5 / 48) false)
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.witness (19 / 192) false)))))
              (Tree.witness (-31 / 96) true))))
        (Tree.witness (64 / 15) true)))
    (Tree.witness (192 / 49) true))

private theorem cover5LLRRRRRRRRRRLRLRLLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (192 / 47) true)))
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.witness (-19 / 64) true))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 48) false)
                        (Tree.witness (-5 / 16) true))
                      (Tree.witness (5 / 48) false)))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 192) false)
              (Tree.witness (-21 / 64) true))
            (Tree.witness (19 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.split
                    (Tree.witness (5 / 48) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (19 / 192) false)
                        (Tree.witness (192 / 47) true))
                      (Tree.witness (19 / 192) false))))
                (Tree.witness (17 / 192) false))
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (-61 / 192) true))))
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.witness (4) true))))))
    (Tree.split
      (Tree.witness (-21 / 64) true)
      (Tree.split
        (Tree.witness (-67 / 192) true)
        (Tree.witness (192 / 47) true))))

private theorem cover5LLRRRRRRRRRRLRLRLLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLLR)

public theorem cover5LLRRRRRRRRRRLRLRLL_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := cover5LLRRRRRRRRRRLRLRLL
private def cover6RRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 23) false)
            (Tree.split
              (Tree.witness (96 / 73) false)
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (4 / 3) false))))
          (Tree.split
            (Tree.witness (24 / 19) false)
            (Tree.split
              (Tree.witness (32 / 27) false)
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (96 / 79) false)))))
        (Tree.witness (48 / 41) false))
      (Tree.witness (64 / 53) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (4 / 3) false))
              (Tree.split
                (Tree.witness (113 / 192) true)
                (Tree.witness (4 / 3) false))))
          (Tree.split
            (Tree.witness (96 / 77) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (6 / 5) false))
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.witness (64 / 53) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 73) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (96 / 83) false)))
      (Tree.witness (192 / 161) false)))

private theorem cover6RRRLR : Exterior false false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 cover6RRRLRTree (by decide +kernel)

public theorem cover6RRRLR_checked : Exterior false false true (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover6RRRLR
private def cover7LLRLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-41 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 24) true)
            (Tree.split
              (Tree.witness (-19 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-37 / 192) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-23 / 96) true))
      (Tree.witness (-7 / 32) true)))

private theorem cover7LLRLRRRLLLLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 cover7LLRLRRRLLLLLTree (by decide +kernel)

private def cover7LLRLRRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 6) true)
          (Tree.witness (48 / 31) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (192 / 115) false))
    (Tree.split
      (Tree.witness (1 / 6) false)
      (Tree.witness (-11 / 48) true)))

private theorem cover7LLRLRRRLLLLRL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 cover7LLRLRRRLLLLRLTree (by decide +kernel)

private def cover7LLRLRRRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (8 / 5) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-13 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (64 / 47) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 21) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-13 / 64) true))))
              (Tree.witness (192 / 133) false))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 96) true)
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (64 / 41) false))
                  (Tree.witness (15679283 / 100000000) false))))))))
    (Tree.witness (4 / 3) false))

private theorem cover7LLRLRRRLLLLRRLLL : Exterior false false false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 1 cover7LLRLRRRLLLLRRLLLTree (by decide +kernel)

private def cover7LLRLRRRLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 125) false))
                  (Tree.witness (15679283 / 100000000) false))))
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
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 137) false)
                (Tree.witness (-35 / 48) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 31) false)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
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
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (96 / 67) false))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover7LLRLRRRLLLLRRLLR : Exterior false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 1 cover7LLRLRRRLLLLRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRLLLLRRLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRLLLLRRLLL) (hr.symm ▸ cover7LLRLRRRLLLLRRLLR)

private def cover7LLRLRRRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 125) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 59) false)
          (Tree.witness (-23 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 21) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-47 / 192) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (48 / 31) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (48 / 11) true))))))
            (Tree.witness (64 / 39) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.witness (3 / 2) false))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-49 / 192) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 61) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.split
                    (Tree.witness (32 / 21) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (32 / 7) true))))))

private theorem cover7LLRLRRRLLLLRRLR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 cover7LLRLRRRLLLLRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRLLLLRRL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRLLLLRRLL) (hr.symm ▸ cover7LLRLRRRLLLLRRLR)

private def cover7LLRLRRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (192 / 151) false))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 96) true)
        (Tree.witness (96 / 67) false))
      (Tree.split
        (Tree.witness (-47 / 192) true)
        (Tree.split
          (Tree.witness (-5 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 11) false)
                (Tree.witness (23 / 192) false))
              (Tree.witness (48 / 31) false))
            (Tree.witness (-43 / 192) true))))))

private theorem cover7LLRLRRRLLLLRRR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) 4 cover7LLRLRRRLLLLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRLLLLRR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRLLLLRRL) (hr.symm ▸ cover7LLRLRRRLLLLRRR)


private theorem cover7LLRLRRRLLLLR : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRLLLLRL) (hr.symm ▸ cover7LLRLRRRLLLLRR)


private theorem cover7LLRLRRRLLLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRLLLLL) (hr.symm ▸ cover7LLRLRRRLLLLR)

private def cover7LLRLRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-11 / 48) true)
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover7LLRLRRRLLLRL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 cover7LLRLRRRLLLRLTree (by decide +kernel)

private def cover7LLRLRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 192) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (1 / 6) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (64 / 39) false))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (192 / 125) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (23 / 192) false)
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.witness (7 / 64) false))))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (32 / 7) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.split
                      (Tree.witness (7 / 64) false)
                      (Tree.witness (25000000 / 5300587) true)))))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (3 / 32) false)))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (64 / 45) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover7LLRLRRRLLLRR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 2 cover7LLRLRRRLLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRLLLR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRLLLRL) (hr.symm ▸ cover7LLRLRRRLLLRR)


private theorem cover7LLRLRRRLLL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRLLLL) (hr.symm ▸ cover7LLRLRRRLLLR)

private def cover7LLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (192 / 133) false))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 19) false)
          (Tree.split
            (Tree.witness (-11 / 48) true)
            (Tree.witness (96 / 59) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 125) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 39) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (48 / 31) false)
                        (Tree.witness (3 / 32) false))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (3 / 32) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 15) true)
                        (Tree.witness (17 / 192) false))
                      (Tree.witness (96 / 23) true))))))
            (Tree.witness (192 / 119) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (48 / 31) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 125) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (17 / 192) false)
                      (Tree.witness (192 / 125) false))
                    (Tree.witness (-1 / 4) true)))))
            (Tree.witness (-19 / 64) true))))))

private theorem cover7LLRLRRRLLR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover7LLRLRRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRLL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRLLL) (hr.symm ▸ cover7LLRLRRRLLR)

private def cover7LLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-43 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1 / 4) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover7LLRLRRRLR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover7LLRLRRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRLL) (hr.symm ▸ cover7LLRLRRRLR)

public theorem cover7LLRLRRRL_checked : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := cover7LLRLRRRL

end CFM.Six.PhaseCover
