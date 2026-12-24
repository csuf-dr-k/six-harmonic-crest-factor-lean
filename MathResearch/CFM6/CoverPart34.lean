module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2LRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 43) false)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 151) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.split
                (Tree.witness (-96 / 23) true)
                (Tree.witness (192 / 181) false)))
            (Tree.witness (47 / 48) false)))
        (Tree.witness (48 / 35) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 49) true)
          (Tree.split
            (Tree.witness (-192 / 49) true)
            (Tree.split
              (Tree.witness (192 / 137) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 125) false)
                  (Tree.witness (3 / 2) false))
                (Tree.split
                  (Tree.witness (-192 / 127) false)
                  (Tree.witness (-64 / 15) true))))))
        (Tree.witness (96 / 67) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 23) true)
          (Tree.split
            (Tree.witness (-96 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 77) false)
                (Tree.witness (31 / 32) false))
              (Tree.witness (-192 / 113) false))))
        (Tree.split
          (Tree.witness (-16 / 3) true)
          (Tree.split
            (Tree.witness (-64 / 13) true)
            (Tree.split
              (Tree.witness (192 / 145) false)
              (Tree.witness (-96 / 17) true)))))))

private theorem cover2LRLLLLL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover2LRLLLLLTree (by decide +kernel)

private def cover2LRLLLLRLTree : Tree :=
  (Tree.witness (16 / 13) false)

private theorem cover2LRLLLLRL : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover2LRLLLLRLTree (by decide +kernel)

private def cover2LRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 143) false)
    (Tree.split
      (Tree.witness (192 / 139) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 13) true)
            (Tree.split
              (Tree.witness (192 / 137) false)
              (Tree.split
                (Tree.witness (32 / 23) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (39 / 64) false)
                    (Tree.witness (192 / 133) false))
                  (Tree.split
                    (Tree.witness (-85 / 96) true)
                    (Tree.witness (192 / 137) false))))))
          (Tree.witness (16 / 11) false))
        (Tree.witness (-192 / 47) true))))

private theorem cover2LRLLLLRRLLL : Exterior true false true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2LRLLLLRRLLLTree (by decide +kernel)

private def cover2LRLLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (4 / 3) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 11) false)
            (Tree.split
              (Tree.witness (64 / 45) false)
              (Tree.witness (-41 / 48) true)))
          (Tree.split
            (Tree.witness (-13 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 64) true)
                  (Tree.witness (64 / 45) false))
                (Tree.witness (-161 / 192) true))
              (Tree.witness (-85 / 96) true))))
        (Tree.witness (24 / 17) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 121) false)
            (Tree.split
              (Tree.witness (-192 / 49) true)
              (Tree.witness (-175 / 192) true)))
          (Tree.witness (-167 / 192) true))
        (Tree.witness (96 / 73) false))))

private theorem cover2LRLLLLRRLLRL : Exterior true false true (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2LRLLLLRRLLRLTree (by decide +kernel)

private def cover2LRLLLLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 23) false)
        (Tree.witness (192 / 55) true))
      (Tree.witness (16 / 5) true))
    (Tree.witness (24 / 19) false))

private theorem cover2LRLLLLRRLLRRL : Exterior true false true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover2LRLLLLRRLLRRLTree (by decide +kernel)

private def cover2LRLLLLRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 47) false)
          (Tree.witness (-79 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (61 / 96) false)
              (Tree.witness (32 / 23) false))
            (Tree.split
              (Tree.witness (2 / 3) false)
              (Tree.witness (48 / 35) false)))
          (Tree.split
            (Tree.witness (113 / 192) false)
            (Tree.witness (-55 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.split
                (Tree.witness (24 / 17) false)
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (24 / 7) true))))
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.witness (192 / 145) false)))
          (Tree.witness (-169 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 35) false)
                  (Tree.witness (19 / 32) false))
                (Tree.witness (29 / 48) false)))
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.split
                (Tree.witness (192 / 145) false)
                (Tree.witness (16 / 5) true))))
          (Tree.witness (-83 / 96) true))))
    (Tree.split
      (Tree.witness (32 / 23) false)
      (Tree.split
        (Tree.witness (4 / 3) false)
        (Tree.split
          (Tree.witness (96 / 71) false)
          (Tree.split
            (Tree.split
              (Tree.witness (109 / 192) false)
              (Tree.witness (192 / 139) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 145) false)
                (Tree.witness (-83 / 96) true))
              (Tree.witness (64 / 47) false)))))))

private theorem cover2LRLLLLRRLLRRRL : Exterior true false true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2LRLLLLRRLLRRRLTree (by decide +kernel)

private def cover2LRLLLLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 149) false)
          (Tree.witness (-175 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 64) false)
              (Tree.witness (192 / 143) false))
            (Tree.witness (187 / 192) false))
          (Tree.witness (-29 / 32) true)))
      (Tree.split
        (Tree.witness (-83 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 48) true)
              (Tree.split
                (Tree.witness (48 / 37) false)
                (Tree.witness (-167 / 192) true)))
            (Tree.witness (-85 / 96) true))
          (Tree.witness (-89 / 96) true))))
    (Tree.split
      (Tree.witness (96 / 73) false)
      (Tree.split
        (Tree.witness (64 / 51) false)
        (Tree.split
          (Tree.witness (64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 96) true)
              (Tree.witness (192 / 143) false))
            (Tree.split
              (Tree.witness (-89 / 96) true)
              (Tree.witness (64 / 49) false)))))))

private theorem cover2LRLLLLRRLLRRRR : Exterior true false true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 cover2LRLLLLRRLLRRRRTree (by decide +kernel)


private theorem cover2LRLLLLRRLLRRR : Exterior true false true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLLRRLLRRRL) (hr.symm ▸ cover2LRLLLLRRLLRRRR)


private theorem cover2LRLLLLRRLLRR : Exterior true false true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2LRLLLLRRLLRRL) (hr.symm ▸ cover2LRLLLLRRLLRRR)


private theorem cover2LRLLLLRRLLR : Exterior true false true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2LRLLLLRRLLRL) (hr.symm ▸ cover2LRLLLLRRLLRR)


private theorem cover2LRLLLLRRLL : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2LRLLLLRRLLL) (hr.symm ▸ cover2LRLLLLRRLLR)

private def cover2LRLLLLRRLRTree : Tree :=
  (Tree.witness (64 / 47) false)

private theorem cover2LRLLLLRRLR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2LRLLLLRRLRTree (by decide +kernel)


private theorem cover2LRLLLLRRL : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLLRRLL) (hr.symm ▸ cover2LRLLLLRRLR)

private def cover2LRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (89 / 96) false)
          (Tree.witness (-48 / 11) true))
        (Tree.split
          (Tree.witness (7 / 8) false)
          (Tree.split
            (Tree.witness (-192 / 47) true)
            (Tree.witness (27 / 32) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (185 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-57 / 64) true)
              (Tree.witness (32 / 27) false))
            (Tree.split
              (Tree.split
                (Tree.witness (59 / 64) false)
                (Tree.witness (-91 / 96) true))
              (Tree.witness (64 / 61) false))))
        (Tree.split
          (Tree.witness (169 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-173 / 192) true)
                  (Tree.witness (137 / 192) false))
                (Tree.witness (-89 / 96) true))
              (Tree.split
                (Tree.witness (-64 / 15) true)
                (Tree.split
                  (Tree.witness (96 / 83) false)
                  (Tree.split
                    (Tree.witness (175 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-23 / 24) true)
                        (Tree.witness (24 / 19) false))
                      (Tree.witness (-23 / 24) true))))))
            (Tree.witness (5 / 6) false)))))
    (Tree.witness (192 / 163) false))

private theorem cover2LRLLLLRRR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover2LRLLLLRRRTree (by decide +kernel)


private theorem cover2LRLLLLRR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLLRRL) (hr.symm ▸ cover2LRLLLLRRR)


private theorem cover2LRLLLLR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2LRLLLLRL) (hr.symm ▸ cover2LRLLLLRR)


private theorem cover2LRLLLL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2LRLLLLL) (hr.symm ▸ cover2LRLLLLR)

public theorem cover2LRLLLL_checked : Exterior true false true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover2LRLLLL
private def cover5LLRRRRRLLLRLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 31) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 5) true)
                  (Tree.witness (-109 / 192) true))
                (Tree.witness (32 / 5) true)))
            (Tree.witness (192 / 31) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 96) true)
                      (Tree.witness (192 / 31) true))
                    (Tree.split
                      (Tree.witness (17 / 96) false)
                      (Tree.split
                        (Tree.witness (64 / 11) true)
                        (Tree.split
                          (Tree.witness (17 / 96) false)
                          (Tree.witness (6) true))))))
                (Tree.witness (6) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.split
                        (Tree.witness (6) true)
                        (Tree.witness (-7 / 12) true)))
                    (Tree.witness (1 / 6) false)))
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-19 / 32) true))))
            (Tree.witness (192 / 35) true))))
      (Tree.witness (192 / 31) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 31) true)
          (Tree.witness (1 / 6) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (-113 / 192) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (6) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.split
                    (Tree.witness (-35 / 64) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (96 / 17) true))))
                (Tree.witness (6) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (11 / 64) false)
                      (Tree.witness (64 / 11) true))
                    (Tree.witness (1 / 6) false)))
                (Tree.witness (64 / 11) true))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (32 / 5) true)
        (Tree.split
          (Tree.witness (192 / 31) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (6) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (6) true)
    (Tree.split
      (Tree.split
        (Tree.witness (6) true)
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 11) true)
                  (Tree.split
                    (Tree.witness (96 / 17) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (64 / 11) true)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLLLRLRRLLLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLLLR)

private def cover5LLRRRRRLLLRLRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.witness (64 / 11) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.split
                    (Tree.witness (192 / 35) true)
                    (Tree.split
                      (Tree.witness (11 / 64) false)
                      (Tree.witness (16 / 3) true))))
                (Tree.witness (64 / 11) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (192 / 35) true))
                    (Tree.witness (31 / 192) false)))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.witness (64 / 11) true)
                    (Tree.witness (31 / 192) false))))))
          (Tree.witness (11 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 5) true)
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.witness (31 / 192) false))
            (Tree.witness (6) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (31 / 192) false))

private theorem cover5LLRRRRRLLLRLRRLLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 35) true)
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 4) true)
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.witness (-23 / 96) true)))
                (Tree.witness (192 / 35) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.witness (192 / 35) true)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (96 / 17) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 35) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 35) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (11 / 64) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (192 / 35) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (96 / 17) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLLR)

public theorem cover5LLRRRRRLLLRLRRLLLL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLL
private def cover5LLRRRRRLRLRLRLLLLRRTree : Tree :=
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
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (31 / 192) false)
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
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-23 / 96) true)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-47 / 192) true)
                              (Tree.witness (-50000000 / 18699419) true))
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (15679283 / 100000000) false)
                                  (Tree.witness (-1 / 4) true))
                                (Tree.witness (15679283 / 100000000) false))
                              (Tree.witness (-50000000 / 38852541) false)))))
                      (Tree.witness (-48 / 37) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRRTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLLLRR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRR
private def cover5LLRRRRRRRLRLLLLLLLLRRLTree : Tree :=
  (Tree.witness (-96 / 37) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-32 / 25) false))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRRLTree : Tree :=
  (Tree.split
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
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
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
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-29 / 48) true)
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))))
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
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLLRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (257 / 1024), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (257 / 1024), (129 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (257 / 1024), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLLLTree : Tree :=
  (Tree.split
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
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-799 / 2048), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-799 / 2048), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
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
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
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
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))))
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
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-799 / 2048), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-799 / 2048), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-799 / 2048), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-799 / 2048), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (257 / 1024), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (257 / 1024), (129 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (257 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (257 / 1024), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLRLTree : Tree :=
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
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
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
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.witness (-60607241 / 100000000) true))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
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
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (581 / 1024), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (581 / 1024), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLRLTree : Tree :=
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
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLRRTree : Tree :=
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
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (65 / 128), (521 / 1024), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (521 / 1024), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-399 / 1024), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-399 / 1024), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLRTree : Tree :=
  Tree.localLeaf

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (-60607241 / 100000000) true))))))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (1 / 4), (129 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (129 / 512), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRRTree : Tree :=
  Tree.localLeaf

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (291 / 512), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (291 / 512), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      Tree.localLeaf)
    (Tree.split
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      Tree.localLeaf))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        Tree.localLeaf
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRLRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        Tree.localLeaf
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (65 / 128), (261 / 512), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (261 / 512), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRRTree : Tree :=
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-199 / 512), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-199 / 512), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRRTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            Tree.localLeaf
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLLLR
private def cover7LLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 192) true)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1 / 4) true))
    (Tree.split
      (Tree.witness (-192 / 65) true)
      (Tree.split
        (Tree.witness (-19 / 96) true)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover7LLRLRLL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover7LLRLRLLTree (by decide +kernel)

private def cover7LLRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (192 / 121) false))
            (Tree.split
              (Tree.witness (-31 / 192) true)
              (Tree.witness (192 / 131) false)))
          (Tree.witness (12 / 7) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 64) true)
              (Tree.witness (192 / 139) false))
            (Tree.witness (-35 / 192) true))
          (Tree.witness (-7 / 32) true))))
    (Tree.witness (96 / 67) false))

private theorem cover7LLRLRLRLLLL : Exterior false false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover7LLRLRLRLLLLTree (by decide +kernel)

private def cover7LLRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.split
                (Tree.witness (-11 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 131) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (64 / 43) false)))
                    (Tree.witness (-48 / 17) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 47) false)
                      (Tree.split
                        (Tree.witness (-19 / 96) true)
                        (Tree.witness (192 / 137) false)))
                    (Tree.witness (-19 / 96) true)))))
            (Tree.split
              (Tree.witness (-13 / 64) true)
              (Tree.split
                (Tree.witness (-3 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.witness (32 / 21) false)
                      (Tree.split
                        (Tree.witness (-43 / 192) true)
                        (Tree.witness (32 / 21) false))))
                  (Tree.witness (-17 / 96) true)))))
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.witness (-43 / 192) true)))
        (Tree.witness (-19 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 119) false)
        (Tree.split
          (Tree.witness (-1 / 6) true)
          (Tree.witness (-5 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 131) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 2) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (96 / 65) false)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (64 / 43) false)))
                    (Tree.witness (192 / 119) false))
                  (Tree.witness (192 / 145) false)))
              (Tree.witness (64 / 43) false)))
          (Tree.witness (32 / 19) false))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 192) true)
                (Tree.split
                  (Tree.witness (48 / 37) false)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (48 / 35) false)))
          (Tree.witness (192 / 131) false)))))

private theorem cover7LLRLRLRLLLR : Exterior false false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover7LLRLRLRLLLRTree (by decide +kernel)


private theorem cover7LLRLRLRLLL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRLRLLLL) (hr.symm ▸ cover7LLRLRLRLLLR)

private def cover7LLRLRLRLLRTree : Tree :=
  (Tree.witness (192 / 127) false)

private theorem cover7LLRLRLRLLR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover7LLRLRLRLLRTree (by decide +kernel)


private theorem cover7LLRLRLRLL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRLRLLL) (hr.symm ▸ cover7LLRLRLRLLR)

private def cover7LLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 32) true)
        (Tree.split
          (Tree.witness (-19 / 96) true)
          (Tree.split
            (Tree.witness (48 / 37) false)
            (Tree.witness (-41 / 192) true))))
      (Tree.split
        (Tree.witness (-23 / 96) true)
        (Tree.split
          (Tree.witness (-41 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 13) false)
                (Tree.witness (-3 / 16) true))
              (Tree.witness (-11 / 48) true))
            (Tree.witness (-15 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-47 / 192) true)
          (Tree.split
            (Tree.witness (48 / 29) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover7LLRLRLRLR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover7LLRLRLRLRTree (by decide +kernel)


private theorem cover7LLRLRLRL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRLRLL) (hr.symm ▸ cover7LLRLRLRLR)

private def cover7LLRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-35 / 192) true))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-64 / 23) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (96 / 73) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-96 / 35) true))
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 19) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (96 / 73) false)))
          (Tree.witness (-192 / 65) true)))))

private theorem cover7LLRLRLRRLLL : Exterior false false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover7LLRLRLRRLLLTree (by decide +kernel)

private def cover7LLRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-192 / 67) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 67) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-37 / 192) true))
                  (Tree.witness (-19 / 96) true))
                (Tree.witness (-96 / 73) false)))
            (Tree.split
              (Tree.witness (-37 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-64 / 49) false))))
          (Tree.split
            (Tree.witness (-32 / 11) true)
            (Tree.witness (-5 / 24) true))))
      (Tree.witness (-96 / 71) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 139) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (24 / 17) false))
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (96 / 73) false)))
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 61) false)
                (Tree.witness (-96 / 71) false))
              (Tree.witness (48 / 31) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 77) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 37) false)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (96 / 73) false)))
                    (Tree.split
                      (Tree.witness (192 / 143) false)
                      (Tree.split
                        (Tree.witness (-96 / 71) false)
                        (Tree.witness (64 / 47) false))))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-37 / 192) true)))
                (Tree.witness (-192 / 143) false))
              (Tree.witness (32 / 25) false)))
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 133) false)
                  (Tree.witness (-11 / 48) true))
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.split
                    (Tree.witness (-192 / 139) false)
                    (Tree.witness (-43 / 192) true))))
              (Tree.witness (48 / 35) false)))))
      (Tree.split
        (Tree.witness (-96 / 71) false)
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.witness (-192 / 133) false)))))

private theorem cover7LLRLRLRRLLR : Exterior false false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 1 cover7LLRLRLRRLLRTree (by decide +kernel)


private theorem cover7LLRLRLRRLL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRLRRLLL) (hr.symm ▸ cover7LLRLRLRRLLR)

private def cover7LLRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-3) true)
      (Tree.witness (96 / 61) false))
    (Tree.split
      (Tree.witness (-96 / 29) true)
      (Tree.split
        (Tree.witness (192 / 125) false)
        (Tree.split
          (Tree.witness (64 / 41) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 61) true)
              (Tree.split
                (Tree.witness (-192 / 131) false)
                (Tree.witness (96 / 65) false)))
            (Tree.witness (-32 / 9) true))))))

private theorem cover7LLRLRLRRLR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover7LLRLRLRRLRTree (by decide +kernel)


private theorem cover7LLRLRLRRL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRLRRLL) (hr.symm ▸ cover7LLRLRLRRLR)

private def cover7LLRLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 24) true)
              (Tree.witness (48 / 41) false))
            (Tree.witness (-3 / 16) true))
          (Tree.witness (-11 / 48) true))
        (Tree.witness (-15 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 11) true)
            (Tree.split
              (Tree.witness (-64 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-19 / 96) true))
                (Tree.witness (-3) true))))
          (Tree.witness (-192 / 67) true))
        (Tree.witness (-3 / 16) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 161) false)
        (Tree.split
          (Tree.witness (15 / 16) false)
          (Tree.witness (-7 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (95 / 96) false)
          (Tree.witness (64 / 55) false))
        (Tree.witness (192 / 179) false))))

private theorem cover7LLRLRLRRRLL : Exterior false false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover7LLRLRLRRRLLTree (by decide +kernel)

private def cover7LLRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-13 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-41 / 192) true))
                (Tree.witness (-192 / 143) false)))
            (Tree.split
              (Tree.witness (-5 / 24) true)
              (Tree.split
                (Tree.witness (-35 / 192) true)
                (Tree.witness (-4 / 3) false))))
          (Tree.witness (-41 / 192) true))
        (Tree.witness (-11 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 161) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-5 / 24) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (96 / 79) false)))
          (Tree.split
            (Tree.witness (32 / 27) false)
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.witness (16 / 13) false))))
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.witness (-49 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (12 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (7 / 64) false))
                (Tree.witness (-64 / 47) false))
              (Tree.witness (61 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.witness (-23 / 96) true))
                (Tree.witness (-16 / 11) false))
              (Tree.witness (192 / 157) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.witness (-49 / 192) true))
                (Tree.witness (-64 / 45) false))
              (Tree.witness (96 / 83) false))))
        (Tree.split
          (Tree.witness (169 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.witness (181 / 192) false))
            (Tree.witness (-7 / 32) true))))))

private theorem cover7LLRLRLRRRLR : Exterior false false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover7LLRLRLRRRLRTree (by decide +kernel)


private theorem cover7LLRLRLRRRL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRLRRRLL) (hr.symm ▸ cover7LLRLRLRRRLR)

private def cover7LLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (-96 / 29) true))
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-64 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 175) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (95 / 96) false)))
            (Tree.split
              (Tree.witness (-48 / 13) true)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 23) false)
              (Tree.witness (-15 / 64) true))
            (Tree.witness (3 / 2) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 5) true)
                (Tree.witness (96 / 71) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-32 / 21) false))
                (Tree.witness (96 / 79) false)))
            (Tree.witness (64 / 49) false))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover7LLRLRLRRRR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover7LLRLRLRRRRTree (by decide +kernel)


private theorem cover7LLRLRLRRR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRLRRRL) (hr.symm ▸ cover7LLRLRLRRRR)


private theorem cover7LLRLRLRR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRLRRL) (hr.symm ▸ cover7LLRLRLRRR)


private theorem cover7LLRLRLR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRLRL) (hr.symm ▸ cover7LLRLRLRR)


private theorem cover7LLRLRL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRLL) (hr.symm ▸ cover7LLRLRLR)

public theorem cover7LLRLRL_checked : Exterior false false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover7LLRLRL

end CFM.Six.PhaseCover
