module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2LRLLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 65) false)
      (Tree.split
        (Tree.witness (24 / 17) false)
        (Tree.split
          (Tree.witness (-192 / 121) false)
          (Tree.witness (64 / 45) false))))
    (Tree.witness (48 / 35) false))

private theorem cover2LRLLLRLLLLL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2LRLLLRLLLLLTree (by decide +kernel)

private def cover2LRLLLRLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 43) false)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 55) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.witness (-73 / 96) true))
              (Tree.witness (96 / 67) false))))
        (Tree.witness (192 / 53) true)))
    (Tree.witness (16 / 5) true))

private theorem cover2LRLLLRLLLLRLLL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2LRLLLRLLLLRLLLTree (by decide +kernel)

private def cover2LRLLLRLLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 71) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 23) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 139) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 23) false)
                        (Tree.witness (-77 / 96) true))
                      (Tree.witness (192 / 137) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 121) false)
                        (Tree.split
                          (Tree.witness (-192 / 119) false)
                          (Tree.witness (-53 / 64) true)))
                      (Tree.witness (192 / 145) false))))
                (Tree.witness (96 / 71) false)))
            (Tree.witness (192 / 137) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 41) false)
                (Tree.witness (192 / 137) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-73 / 96) true)
                    (Tree.split
                      (Tree.witness (-51 / 64) true)
                      (Tree.witness (48 / 35) false)))
                  (Tree.witness (-19 / 24) true))
                (Tree.witness (-77 / 96) true)))
            (Tree.split
              (Tree.witness (96 / 67) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 45) false)
                  (Tree.split
                    (Tree.witness (192 / 137) false)
                    (Tree.split
                      (Tree.witness (-8 / 5) false)
                      (Tree.witness (24 / 17) false))))
                (Tree.witness (192 / 59) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-77 / 96) true)
                      (Tree.split
                        (Tree.witness (-64 / 41) false)
                        (Tree.witness (-19 / 24) true)))
                    (Tree.witness (-192 / 121) false))
                  (Tree.witness (-48 / 31) false))
                (Tree.witness (-13 / 16) true)))
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 23) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-8 / 5) false)
                        (Tree.split
                          (Tree.witness (-73 / 192) true)
                          (Tree.witness (48 / 35) false)))
                      (Tree.witness (-25 / 64) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 61) false)
                      (Tree.witness (48 / 35) false))
                    (Tree.witness (-192 / 119) false)))
                (Tree.witness (192 / 145) false))))))
      (Tree.split
        (Tree.witness (24 / 7) true)
        (Tree.split
          (Tree.witness (192 / 55) true)
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 5) true)
              (Tree.witness (-163 / 192) true))
            (Tree.witness (192 / 59) true))))))

private theorem cover2LRLLLRLLLLRLLRL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 cover2LRLLLRLLLLRLLRLTree (by decide +kernel)

private def cover2LRLLLRLLLLRLLRRTree : Tree :=
  (Tree.witness (192 / 139) false)

private theorem cover2LRLLLRLLLLRLLRR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2LRLLLRLLLLRLLRRTree (by decide +kernel)


private theorem cover2LRLLLRLLLLRLLR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLRLLLLRLLRL) (hr.symm ▸ cover2LRLLLRLLLLRLLRR)


private theorem cover2LRLLLRLLLLRLL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLRLLLLRLLL) (hr.symm ▸ cover2LRLLLRLLLLRLLR)

private def cover2LRLLLRLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 45) false)
            (Tree.witness (-64 / 41) false))
          (Tree.witness (-64 / 43) false))
        (Tree.split
          (Tree.witness (32 / 9) true)
          (Tree.witness (-35 / 48) true)))
      (Tree.witness (-31 / 48) true))
    (Tree.split
      (Tree.witness (24 / 17) false)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (96 / 29) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover2LRLLLRLLLLRLRL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2LRLLLRLLLLRLRLTree (by decide +kernel)

private def cover2LRLLLRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 21) false)
        (Tree.split
          (Tree.witness (64 / 49) false)
          (Tree.witness (-32 / 21) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.split
                (Tree.witness (-96 / 61) false)
                (Tree.split
                  (Tree.witness (-8 / 5) false)
                  (Tree.witness (-51 / 64) true))))
            (Tree.witness (-8 / 5) false))
          (Tree.witness (-32 / 21) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 32) true)
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.split
                (Tree.witness (192 / 145) false)
                (Tree.witness (-161 / 192) true))))
          (Tree.witness (-5 / 6) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 137) false)
          (Tree.witness (-64 / 39) false))
        (Tree.witness (48 / 35) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 17) false)
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (192 / 139) false)))
              (Tree.witness (-1 / 2) true))
            (Tree.split
              (Tree.split
                (Tree.witness (4 / 3) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.witness (-192 / 121) false))
                  (Tree.split
                    (Tree.witness (48 / 35) false)
                    (Tree.witness (-96 / 59) false))))
              (Tree.witness (64 / 47) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 5) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-96 / 61) false)
              (Tree.split
                (Tree.witness (-96 / 59) false)
                (Tree.split
                  (Tree.witness (-1 / 2) true)
                  (Tree.split
                    (Tree.witness (192 / 143) false)
                    (Tree.witness (-192 / 119) false)))))))
        (Tree.split
          (Tree.witness (96 / 71) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.witness (192 / 139) false))
            (Tree.split
              (Tree.witness (-32 / 19) false)
              (Tree.witness (192 / 145) false)))))))

private theorem cover2LRLLLRLLLLRLRR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 cover2LRLLLRLLLLRLRRTree (by decide +kernel)


private theorem cover2LRLLLRLLLLRLR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLRLLLLRLRL) (hr.symm ▸ cover2LRLLLRLLLLRLRR)


private theorem cover2LRLLLRLLLLRL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2LRLLLRLLLLRLL) (hr.symm ▸ cover2LRLLLRLLLLRLR)

private def cover2LRLLLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 55) true)
    (Tree.split
      (Tree.witness (64 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 55) true)
              (Tree.witness (-77 / 96) true))
            (Tree.witness (192 / 55) true))
          (Tree.witness (-5 / 6) true))
        (Tree.witness (96 / 31) true))))

private theorem cover2LRLLLRLLLLRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2LRLLLRLLLLRRTree (by decide +kernel)


private theorem cover2LRLLLRLLLLR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2LRLLLRLLLLRL) (hr.symm ▸ cover2LRLLLRLLLLRR)


private theorem cover2LRLLLRLLLL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2LRLLLRLLLLL) (hr.symm ▸ cover2LRLLLRLLLLR)

private def cover2LRLLLRLLLRTree : Tree :=
  (Tree.witness (4 / 3) false)

private theorem cover2LRLLLRLLLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2LRLLLRLLLRTree (by decide +kernel)


private theorem cover2LRLLLRLLL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLRLLLL) (hr.symm ▸ cover2LRLLLRLLLR)

private def cover2LRLLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 27) false)
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (1) false)))
          (Tree.witness (192 / 157) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-8 / 5) false)
          (Tree.split
            (Tree.witness (48 / 35) false)
            (Tree.split
              (Tree.witness (-48 / 29) false)
              (Tree.witness (4 / 3) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.witness (63 / 64) false))
            (Tree.witness (-12 / 7) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 19) false)
                (Tree.witness (-192 / 113) false))
              (Tree.witness (47 / 48) false))
            (Tree.split
              (Tree.witness (-192 / 109) false)
              (Tree.witness (32 / 29) false))))))
    (Tree.witness (32 / 29) false))

private theorem cover2LRLLLRLLRLL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover2LRLLLRLLRLLTree (by decide +kernel)

private def cover2LRLLLRLLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 47) false)
        (Tree.split
          (Tree.witness (-32 / 19) false)
          (Tree.witness (-11 / 32) true)))
      (Tree.witness (-96 / 59) false))
    (Tree.witness (16 / 13) false))

private theorem cover2LRLLLRLLRLRLLLLL : Exterior true false true (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 cover2LRLLLRLLRLRLLLLLTree (by decide +kernel)

private def cover2LRLLLRLLRLRLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 73) false)
          (Tree.witness (-8 / 5) false))
        (Tree.witness (4 / 3) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (4 / 3) false)
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.witness (96 / 71) false)
                    (Tree.split
                      (Tree.witness (-13 / 16) true)
                      (Tree.split
                        (Tree.witness (-5 / 6) true)
                        (Tree.witness (-11 / 32) true))))))
              (Tree.witness (-11 / 32) true))
            (Tree.witness (-11 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 59) false)
              (Tree.split
                (Tree.witness (-192 / 119) false)
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.witness (96 / 71) false)
                    (Tree.witness (-96 / 59) false)))))
            (Tree.split
              (Tree.witness (-96 / 59) false)
              (Tree.witness (-17 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 71) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 143) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 73) false)
                    (Tree.witness (-27 / 32) true))
                  (Tree.witness (-83 / 96) true)))
              (Tree.witness (96 / 71) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-157 / 192) true)
              (Tree.witness (96 / 71) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 39) false)
                (Tree.witness (-55 / 64) true))
              (Tree.split
                (Tree.witness (192 / 143) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 145) false)
                    (Tree.witness (-64 / 39) false))
                  (Tree.witness (-41 / 48) true))))))))
    (Tree.split
      (Tree.witness (48 / 35) false)
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.witness (96 / 71) false))))

private theorem cover2LRLLLRLLRLRLLLLRLLL : Exterior true false true (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) 4 cover2LRLLLRLLRLRLLLLRLLLTree (by decide +kernel)

private def cover2LRLLLRLLRLRLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 64) true)
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.witness (-192 / 115) false)))
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (64 / 49) false))
                (Tree.witness (3 / 64) false))
              (Tree.witness (-65 / 192) true))
            (Tree.witness (-67 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 29) false)
                (Tree.witness (-163 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (64 / 49) false))
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 151) false)
                    (Tree.witness (-83 / 96) true)))))
            (Tree.witness (-1 / 3) true)))))
    (Tree.witness (-11 / 32) true))

private theorem cover2LRLLLRLLRLRLLLLRLLR : Exterior true false true (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 4 cover2LRLLLRLLRLRLLLLRLLRTree (by decide +kernel)


private theorem cover2LRLLLRLLRLRLLLLRLL : Exterior true false true (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLRLLRLRLLLLRLLL) (hr.symm ▸ cover2LRLLLRLLRLRLLLLRLLR)

private def cover2LRLLLRLLRLRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 39) false)
      (Tree.split
        (Tree.witness (-48 / 29) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 59) false)
                (Tree.witness (-25 / 64) true))
              (Tree.witness (-35 / 96) true))
            (Tree.witness (-192 / 119) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 59) false)
                  (Tree.split
                    (Tree.witness (-64 / 39) false)
                    (Tree.witness (-53 / 64) true)))
                (Tree.witness (192 / 143) false)))
            (Tree.witness (-64 / 39) false)))))
    (Tree.split
      (Tree.witness (-192 / 115) false)
      (Tree.split
        (Tree.witness (-192 / 115) false)
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 115) false)
                (Tree.witness (-17 / 48) true))
              (Tree.witness (-23 / 64) true))
            (Tree.witness (-48 / 29) false))))))

private theorem cover2LRLLLRLLRLRLLLLRLR : Exterior true false true (⟨(-1 / 8), (0), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 8), (0), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 3 cover2LRLLLRLLRLRLLLLRLRTree (by decide +kernel)


private theorem cover2LRLLLRLLRLRLLLLRL : Exterior true false true (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 2 (hl.symm ▸ cover2LRLLLRLLRLRLLLLRLL) (hr.symm ▸ cover2LRLLLRLLRLRLLLLRLR)

private def cover2LRLLLRLLRLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (24 / 19) false)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 51) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 151) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 51) false)
                    (Tree.witness (-57 / 64) true))
                  (Tree.witness (24 / 19) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 8) true)
                  (Tree.witness (32 / 25) false))
                (Tree.split
                  (Tree.witness (-83 / 96) true)
                  (Tree.split
                    (Tree.witness (24 / 19) false)
                    (Tree.witness (-7 / 8) true)))))
            (Tree.split
              (Tree.witness (24 / 19) false)
              (Tree.witness (-57 / 64) true))))
        (Tree.witness (192 / 151) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 59) false)
            (Tree.witness (-163 / 192) true))
          (Tree.witness (-55 / 64) true))
        (Tree.split
          (Tree.witness (64 / 47) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.split
                (Tree.witness (4 / 3) false)
                (Tree.split
                  (Tree.witness (-55 / 64) true)
                  (Tree.witness (4 / 3) false))))
            (Tree.witness (192 / 61) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 29) false)
            (Tree.split
              (Tree.witness (64 / 51) false)
              (Tree.witness (-167 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.split
                  (Tree.witness (-57 / 64) true)
                  (Tree.split
                    (Tree.witness (-32 / 19) false)
                    (Tree.witness (-43 / 48) true))))
              (Tree.witness (-85 / 96) true))
            (Tree.witness (-173 / 192) true)))
        (Tree.split
          (Tree.witness (96 / 77) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 25) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-12 / 7) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-65 / 192) true)
                        (Tree.witness (-7 / 8) true))
                      (Tree.witness (-43 / 48) true)))
                  (Tree.witness (32 / 25) false)))
              (Tree.witness (-192 / 113) false))
            (Tree.split
              (Tree.witness (192 / 151) false)
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.witness (192 / 151) false)))))))))

private theorem cover2LRLLLRLLRLRLLLLRR : Exterior true false true (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 2 cover2LRLLLRLLRLRLLLLRRTree (by decide +kernel)


private theorem cover2LRLLLRLLRLRLLLLR : Exterior true false true (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 (hl.symm ▸ cover2LRLLLRLLRLRLLLLRL) (hr.symm ▸ cover2LRLLLRLLRLRLLLLRR)


private theorem cover2LRLLLRLLRLRLLLL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover2LRLLLRLLRLRLLLLL) (hr.symm ▸ cover2LRLLLRLLRLRLLLLR)

private def cover2LRLLLRLLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (4 / 3) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.witness (192 / 143) false)))
            (Tree.witness (-27 / 64) true))
          (Tree.witness (-35 / 96) true)))
      (Tree.witness (32 / 25) false)))

private theorem cover2LRLLLRLLRLRLLLR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2LRLLLRLLRLRLLLRTree (by decide +kernel)


private theorem cover2LRLLLRLLRLRLLL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLRLLRLRLLLL) (hr.symm ▸ cover2LRLLLRLLRLRLLLR)

private def cover2LRLLLRLLRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 3) true)
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 79) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 37) false)
          (Tree.witness (96 / 79) false))
        (Tree.witness (-21 / 64) true))))

private theorem cover2LRLLLRLLRLRLLRLL : Exterior true false true (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 1 cover2LRLLLRLLRLRLLRLLTree (by decide +kernel)

private def cover2LRLLLRLLRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-21 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.witness (8 / 7) false))
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-173 / 192) true)
                    (Tree.witness (96 / 77) false))
                  (Tree.witness (-1 / 3) true))
                (Tree.split
                  (Tree.witness (-85 / 96) true)
                  (Tree.witness (-59 / 192) true)))))
          (Tree.split
            (Tree.witness (192 / 157) false)
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.witness (16 / 13) false)
                (Tree.split
                  (Tree.witness (64 / 51) false)
                  (Tree.witness (-67 / 192) true))))))
        (Tree.witness (-67 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 7) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 113) false)
                      (Tree.witness (-173 / 192) true))
                    (Tree.witness (96 / 77) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 41) false)
                      (Tree.witness (1 / 24) false))
                    (Tree.witness (-31 / 96) true)))
                (Tree.witness (-192 / 113) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-169 / 192) true)
                    (Tree.split
                      (Tree.witness (-12 / 7) false)
                      (Tree.witness (-57 / 64) true)))
                  (Tree.witness (-11 / 32) true))
                (Tree.witness (-12 / 7) false))
              (Tree.witness (-43 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 9) false)
              (Tree.witness (192 / 169) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.witness (-96 / 55) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 51) false)
                      (Tree.witness (-11 / 12) true))
                    (Tree.witness (24 / 19) false))
                  (Tree.witness (-21 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 32) true)
                    (Tree.split
                      (Tree.witness (-96 / 55) false)
                      (Tree.witness (-29 / 32) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 55) false)
                      (Tree.witness (-89 / 96) true))
                    (Tree.split
                      (Tree.witness (-16 / 9) false)
                      (Tree.split
                        (Tree.witness (-17 / 48) true)
                        (Tree.witness (-89 / 96) true)))))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.witness (1 / 64) false))
          (Tree.witness (-17 / 48) true)))))

private theorem cover2LRLLLRLLRLRLLRLR : Exterior true false true (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 1 cover2LRLLLRLLRLRLLRLRTree (by decide +kernel)


private theorem cover2LRLLLRLLRLRLLRL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover2LRLLLRLLRLRLLRLL) (hr.symm ▸ cover2LRLLLRLLRLRLLRLR)

private def cover2LRLLLRLLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-37 / 96) true)
      (Tree.witness (32 / 27) false))
    (Tree.split
      (Tree.witness (-19 / 48) true)
      (Tree.split
        (Tree.witness (-67 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 155) false)
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.witness (192 / 161) false)))
            (Tree.witness (-35 / 96) true))
          (Tree.witness (-73 / 192) true)))))

private theorem cover2LRLLLRLLRLRLLRR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2LRLLLRLLRLRLLRRTree (by decide +kernel)


private theorem cover2LRLLLRLLRLRLLR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLRLLRLRLLRL) (hr.symm ▸ cover2LRLLLRLLRLRLLRR)


private theorem cover2LRLLLRLLRLRLL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLRLLRLRLLL) (hr.symm ▸ cover2LRLLLRLLRLRLLR)

private def cover2LRLLLRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 59) false)
      (Tree.split
        (Tree.witness (-96 / 59) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.split
                (Tree.witness (-96 / 59) false)
                (Tree.witness (-41 / 48) true)))
            (Tree.witness (-32 / 19) false))
          (Tree.witness (-8 / 5) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-12 / 7) false)
        (Tree.split
          (Tree.witness (96 / 73) false)
          (Tree.witness (-48 / 29) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.split
                (Tree.witness (192 / 143) false)
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.witness (4 / 3) false))))
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.witness (-77 / 192) true)))
          (Tree.witness (-48 / 29) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 143) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (4 / 3) false)
                    (Tree.witness (-64 / 39) false))
                  (Tree.witness (64 / 49) false)))
              (Tree.witness (96 / 71) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 113) false)
                (Tree.split
                  (Tree.witness (-192 / 113) false)
                  (Tree.split
                    (Tree.witness (192 / 151) false)
                    (Tree.witness (-32 / 19) false))))
              (Tree.witness (32 / 25) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 59) false)
              (Tree.split
                (Tree.witness (-32 / 19) false)
                (Tree.split
                  (Tree.witness (-32 / 19) false)
                  (Tree.witness (192 / 149) false))))
            (Tree.witness (-192 / 113) false))))))

private theorem cover2LRLLLRLLRLRLRL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2LRLLLRLLRLRLRLTree (by decide +kernel)

private def cover2LRLLLRLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 37) false)
      (Tree.split
        (Tree.witness (-64 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 37) false)
                (Tree.split
                  (Tree.witness (1 / 64) false)
                  (Tree.split
                    (Tree.witness (1 / 48) false)
                    (Tree.witness (-179 / 192) true))))
              (Tree.split
                (Tree.witness (-192 / 109) false)
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 109) false)
                      (Tree.witness (-35 / 96) true))
                    (Tree.witness (-96 / 55) false))))))
          (Tree.witness (-192 / 113) false))))
    (Tree.split
      (Tree.witness (-64 / 35) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.witness (-64 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 9) false)
              (Tree.split
                (Tree.witness (-96 / 53) false)
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (96 / 79) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.split
                    (Tree.witness (-71 / 192) true)
                    (Tree.witness (-16 / 9) false))))
              (Tree.witness (-25 / 64) true)))
          (Tree.witness (-16 / 9) false)))))

private theorem cover2LRLLLRLLRLRLRR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 cover2LRLLLRLLRLRLRRTree (by decide +kernel)


private theorem cover2LRLLLRLLRLRLR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLRLLRLRLRL) (hr.symm ▸ cover2LRLLLRLLRLRLRR)


private theorem cover2LRLLLRLLRLRL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2LRLLLRLLRLRLL) (hr.symm ▸ cover2LRLLLRLLRLRLR)

private def cover2LRLLLRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 51) false)
            (Tree.split
              (Tree.witness (96 / 29) true)
              (Tree.split
                (Tree.witness (-57 / 64) true)
                (Tree.witness (64 / 51) false))))
          (Tree.witness (96 / 29) true)))
      (Tree.witness (96 / 31) true))
    (Tree.split
      (Tree.split
        (Tree.witness (1) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 157) false)
                  (Tree.witness (-89 / 96) true))
                (Tree.witness (16 / 13) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (1) false)
                  (Tree.witness (7 / 192) false))
                (Tree.split
                  (Tree.witness (191 / 192) false)
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (192 / 169) false)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 175) false)
                  (Tree.witness (-15 / 16) true))
                (Tree.split
                  (Tree.witness (192 / 157) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 163) false)
                      (Tree.witness (-11 / 12) true))
                    (Tree.witness (-15 / 16) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 91) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-29 / 32) true)
                          (Tree.witness (32 / 29) false))
                        (Tree.witness (-1 / 3) true)))
                    (Tree.witness (61 / 64) false))
                  (Tree.split
                    (Tree.witness (5 / 192) false)
                    (Tree.witness (-31 / 32) true)))
                (Tree.split
                  (Tree.witness (12 / 11) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-179 / 192) true)
                          (Tree.split
                            (Tree.witness (48 / 41) false)
                            (Tree.witness (-181 / 192) true)))
                        (Tree.witness (-67 / 192) true)))
                    (Tree.split
                      (Tree.witness (12 / 11) false)
                      (Tree.witness (-181 / 192) true)))))))
          (Tree.witness (96 / 91) false)))
      (Tree.split
        (Tree.witness (95 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 53) false)
            (Tree.split
              (Tree.witness (96 / 77) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (191 / 192) false)
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (64 / 55) false)))
                (Tree.witness (16 / 13) false))))
          (Tree.witness (32 / 27) false)))))

private theorem cover2LRLLLRLLRLRRL : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover2LRLLLRLLRLRRLTree (by decide +kernel)

private def cover2LRLLLRLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 53) false)
          (Tree.witness (-192 / 119) false))
        (Tree.split
          (Tree.witness (64 / 51) false)
          (Tree.witness (-7 / 8) true)))
      (Tree.witness (-167 / 192) true))
    (Tree.split
      (Tree.witness (192 / 151) false)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 77) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.witness (32 / 11) true))
            (Tree.split
              (Tree.witness (-12 / 7) false)
              (Tree.witness (16 / 13) false))))
        (Tree.witness (48 / 17) true))))

private theorem cover2LRLLLRLLRLRRRL : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2LRLLLRLLRLRRRLTree (by decide +kernel)

private def cover2LRLLLRLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 61) false)
        (Tree.witness (-12 / 7) false))
      (Tree.witness (187 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 37) false)
                (Tree.witness (-11 / 12) true))
              (Tree.witness (-179 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 32) true)
                    (Tree.split
                      (Tree.witness (7 / 192) false)
                      (Tree.witness (-31 / 96) true)))
                  (Tree.witness (-175 / 192) true))
                (Tree.witness (-15 / 16) true))
              (Tree.witness (-61 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 109) false)
                    (Tree.witness (-65 / 192) true))
                  (Tree.witness (-96 / 55) false))
                (Tree.witness (47 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-89 / 96) true)
                    (Tree.witness (-21 / 64) true))
                  (Tree.witness (-15 / 16) true))
                (Tree.witness (-185 / 192) true)))))
        (Tree.witness (-192 / 109) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-181 / 192) true)
          (Tree.split
            (Tree.witness (-31 / 32) true)
            (Tree.split
              (Tree.witness (89 / 96) false)
              (Tree.witness (-95 / 96) true))))
        (Tree.witness (-185 / 192) true))))

private theorem cover2LRLLLRLLRLRRRRL : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 0 cover2LRLLLRLLRLRRRRLTree (by decide +kernel)

private def cover2LRLLLRLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 27) false)
        (Tree.witness (-192 / 107) false))
      (Tree.witness (31 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 157) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 161) false)
                  (Tree.witness (-192 / 109) false))
                (Tree.witness (48 / 41) false)))
            (Tree.witness (96 / 77) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 83) false)
                  (Tree.witness (-16 / 9) false))
                (Tree.witness (187 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 35) false)
                        (Tree.witness (-179 / 192) true))
                      (Tree.witness (192 / 161) false))
                    (Tree.witness (-35 / 96) true))
                  (Tree.witness (-96 / 53) false))
                (Tree.split
                  (Tree.witness (192 / 175) false)
                  (Tree.split
                    (Tree.witness (-15 / 16) true)
                    (Tree.split
                      (Tree.witness (-185 / 192) true)
                      (Tree.witness (32 / 29) false))))))
            (Tree.split
              (Tree.witness (191 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.witness (-32 / 17) false))
                (Tree.witness (192 / 163) false)))))
        (Tree.witness (-24 / 13) false))
      (Tree.split
        (Tree.witness (32 / 29) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 16) true)
            (Tree.witness (192 / 161) false))
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 24) false)
              (Tree.witness (-63 / 64) true))
            (Tree.witness (64 / 59) false))))))

private theorem cover2LRLLLRLLRLRRRRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2LRLLLRLLRLRRRRRTree (by decide +kernel)


private theorem cover2LRLLLRLLRLRRRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLRLLRLRRRRL) (hr.symm ▸ cover2LRLLLRLLRLRRRRR)


private theorem cover2LRLLLRLLRLRRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLRLLRLRRRL) (hr.symm ▸ cover2LRLLLRLLRLRRRR)


private theorem cover2LRLLLRLLRLRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2LRLLLRLLRLRRL) (hr.symm ▸ cover2LRLLLRLLRLRRR)


private theorem cover2LRLLLRLLRLR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2LRLLLRLLRLRL) (hr.symm ▸ cover2LRLLLRLLRLRR)


private theorem cover2LRLLLRLLRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2LRLLLRLLRLL) (hr.symm ▸ cover2LRLLLRLLRLR)

private def cover2LRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (16 / 13) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 71) false)
          (Tree.witness (-19 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (192 / 151) false)))
            (Tree.witness (-91 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.witness (6 / 5) false))
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 107) false)
                      (Tree.witness (-7 / 16) true))
                    (Tree.witness (-19 / 48) true)))))
            (Tree.witness (-89 / 192) true))))
      (Tree.witness (192 / 169) false)))

private theorem cover2LRLLLRLLRR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover2LRLLLRLLRRTree (by decide +kernel)


private theorem cover2LRLLLRLLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLRLLRL) (hr.symm ▸ cover2LRLLLRLLRR)


private theorem cover2LRLLLRLL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLRLLL) (hr.symm ▸ cover2LRLLLRLLR)

public theorem cover2LRLLLRLL_checked : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := cover2LRLLLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLLTree : Tree :=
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
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLRLTree : Tree :=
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
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-39 / 64) true)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (5 / 32) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-39 / 64) true)
      (Tree.split
        (Tree.split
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
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-39 / 64) true))))))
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
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-17 / 64) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true)))))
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
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRLRTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-39 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-39 / 64) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-195 / 512), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRRTree : Tree :=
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
                  (Tree.witness (5 / 32) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-192 / 149) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 41) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (192 / 41) true))))
        (Tree.witness (5 / 32) false))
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
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-39 / 64) true)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (192 / 41) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (5 / 32) false)
                          (Tree.witness (-39 / 64) true)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (5 / 32) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLRTree : Tree :=
  (Tree.witness (5 / 32) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRR
private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (192 / 43) true))
          (Tree.witness (-192 / 145) false))
        (Tree.witness (-48 / 37) false))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.witness (-64 / 49) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-192 / 145) false))
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.split
                      (Tree.witness (-21 / 32) true)
                      (Tree.split
                        (Tree.witness (-4 / 3) false)
                        (Tree.witness (-31 / 48) true)))))
                (Tree.witness (32 / 7) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-21 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (-192 / 145) false)
                      (Tree.witness (192 / 43) true)))
                  (Tree.witness (-96 / 73) false))
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (9 / 64) false)
                            (Tree.witness (-125 / 192) true))
                          (Tree.witness (-125 / 192) true))
                        (Tree.witness (-125 / 192) true))
                      (Tree.witness (192 / 43) true))
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 43) true)
                            (Tree.split
                              (Tree.witness (192 / 43) true)
                              (Tree.witness (9 / 64) false)))
                          (Tree.witness (192 / 43) true))
                        (Tree.witness (9 / 64) false))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-21 / 32) true)
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (-31 / 48) true)))
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.split
                          (Tree.witness (-4 / 3) false)
                          (Tree.witness (-125 / 192) true))))))
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-125 / 192) true))))))
        (Tree.witness (-192 / 145) false))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.witness (32 / 7) true)))
        (Tree.witness (-127 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (48 / 11) true))))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 43) true)
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (-192 / 145) false))
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 43) true)
                        (Tree.split
                          (Tree.witness (9 / 64) false)
                          (Tree.witness (48 / 11) true)))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 145) false)
                          (Tree.witness (48 / 11) true))
                        (Tree.split
                          (Tree.witness (-192 / 145) false)
                          (Tree.split
                            (Tree.witness (-4 / 3) false)
                            (Tree.split
                              (Tree.witness (-4 / 3) false)
                              (Tree.witness (48 / 11) true))))))
                    (Tree.witness (48 / 11) true)))
                (Tree.witness (48 / 11) true))))
          (Tree.witness (192 / 43) true)))
      (Tree.witness (192 / 43) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-96 / 73) false))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-192 / 145) false))
          (Tree.witness (192 / 43) true)))
      (Tree.witness (48 / 11) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (-4 / 3) false))
                    (Tree.witness (192 / 43) true))))
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-4 / 3) false)
                          (Tree.witness (-9 / 32) true))
                        (Tree.split
                          (Tree.witness (-4 / 3) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-192 / 145) false))
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-4 / 3) false))))))
            (Tree.witness (-192 / 145) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-192 / 145) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-4 / 3) false))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (48 / 11) true)))
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (-55 / 192) true))))
          (Tree.witness (48 / 11) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRRTree : Tree :=
  (Tree.witness (192 / 43) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-4 / 3) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 145) false)
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (9 / 64) false)
                            (Tree.witness (-192 / 145) false))
                          (Tree.witness (192 / 43) true))))
                    (Tree.witness (-4 / 3) false))
                  (Tree.witness (-96 / 73) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (9 / 64) false)
                      (Tree.witness (192 / 43) true)))
                  (Tree.witness (-96 / 73) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-4 / 3) false))
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (9 / 64) false))))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (25 / 192) false))))
        (Tree.witness (-96 / 73) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-127 / 192) true))))
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (13 / 96) false))
                  (Tree.witness (-96 / 73) false))
                (Tree.witness (192 / 43) true))
              (Tree.witness (13 / 96) false))))
        (Tree.witness (-125 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRLTree : Tree :=
  (Tree.split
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
          (Tree.witness (-53 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 145) false))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-192 / 145) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-4 / 3) false))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.witness (-192 / 143) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (48 / 11) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (9 / 64) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-13 / 48) true))
                  (Tree.witness (-4 / 3) false))
                (Tree.witness (-192 / 145) false))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-192 / 145) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (13 / 96) false)))
                  (Tree.witness (13 / 96) false))
                (Tree.witness (-4 / 3) false))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (48 / 11) true))
                  (Tree.witness (-4 / 3) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (48 / 11) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.witness (13 / 96) false))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-4 / 3) false)
                      (Tree.witness (9 / 64) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-1638027 / 6250000) true)))))))))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-192 / 145) false))
              (Tree.witness (192 / 43) true))
            (Tree.witness (9 / 64) false))
          (Tree.witness (48 / 11) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 11) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (192 / 43) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (13 / 96) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-192 / 143) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-17 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (48 / 11) true))
            (Tree.witness (-192 / 143) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (-13 / 48) true))
            (Tree.witness (13 / 96) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (192 / 43) true))
            (Tree.witness (13 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (192 / 43) true))))
            (Tree.witness (9 / 64) false)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 145) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-13 / 48) true))
                    (Tree.witness (-192 / 145) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.split
                        (Tree.witness (-4 / 3) false)
                        (Tree.witness (-13 / 48) true)))
                    (Tree.witness (-192 / 145) false)))))
            (Tree.witness (-4 / 3) false))
          (Tree.witness (-96 / 73) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (48 / 11) true)))))
          (Tree.witness (-192 / 145) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 145) false))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.witness (-4 / 3) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (48 / 11) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 143) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 145) false)))
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 143) false))
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.witness (-192 / 143) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-4 / 3) false)))))
            (Tree.witness (-192 / 143) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (37 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (37 / 64), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (192 / 43) true))))
            (Tree.witness (192 / 43) true)))
        (Tree.witness (192 / 43) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-125 / 192) true))
            (Tree.witness (-125 / 192) true)))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (48 / 11) true))
                (Tree.witness (-192 / 143) false))
              (Tree.witness (-192 / 145) false))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-127 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-4 / 3) false))
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (48 / 11) true))))
            (Tree.witness (192 / 43) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 145) false)
                          (Tree.witness (48 / 11) true))
                        (Tree.witness (-4 / 3) false))
                      (Tree.witness (-96 / 73) false))
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-192 / 145) false)))))
              (Tree.witness (-4 / 3) false))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-31 / 48) true))
                    (Tree.witness (-31 / 48) true)))))
            (Tree.witness (-41 / 64) true)))))
    (Tree.witness (-4 / 3) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-64 / 49) false))
            (Tree.witness (192 / 41) true))
          (Tree.witness (-21 / 32) true))
        (Tree.witness (192 / 43) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.witness (-31 / 48) true)))
      (Tree.split
        (Tree.witness (-2 / 3) true)
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-192 / 143) false))
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-2 / 3) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRRRRRL

end CFM.Six.PhaseCover
