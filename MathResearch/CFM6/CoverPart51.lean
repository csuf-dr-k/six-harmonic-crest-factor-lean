module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.witness (25000000 / 5300587) false))
                    (Tree.witness (25000000 / 5300587) false)))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (25000000 / 5300587) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) false)
                        (Tree.witness (1 / 64) false)))
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (25000000 / 5300587) false))))
                (Tree.witness (-1) true)))
            (Tree.witness (32 / 7) false))
          (Tree.witness (25000000 / 5300587) false)))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (5 / 192) false))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (5 / 192) false)
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (0) false))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 48) true)
                      (Tree.witness (25000000 / 5300587) false))
                    (Tree.witness (25000000 / 5300587) false)))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (25000000 / 5300587) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 41) true)
                  (Tree.split
                    (Tree.witness (1 / 192) false)
                    (Tree.witness (-23 / 64) true)))
                (Tree.witness (-192 / 191) true)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) false)
                (Tree.witness (-1) true))))))
      (Tree.witness (-1) true)))

private theorem cover2RLRRLRLLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2RLRRLRLLLLLTree (by decide +kernel)

private def cover2RLRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) false)
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (25000000 / 5300587) false)))
      (Tree.witness (-1) true)))

private theorem cover2RLRRLRLLLLR : Exterior true false true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2RLRRLRLLLLRTree (by decide +kernel)


private theorem cover2RLRRLRLLLL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLRRLRLLLLL) (hr.symm ▸ cover2RLRRLRLLLLR)

private def cover2RLRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) false)
      (Tree.split
        (Tree.witness (25000000 / 5300587) false)
        (Tree.split
          (Tree.witness (-192 / 35) true)
          (Tree.split
            (Tree.witness (-64 / 59) true)
            (Tree.witness (25000000 / 5300587) false)))))
    (Tree.witness (25000000 / 5300587) false))

private theorem cover2RLRRLRLLLR : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2RLRRLRLLLRTree (by decide +kernel)


private theorem cover2RLRRLRLLL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLRRLRLLLL) (hr.symm ▸ cover2RLRRLRLLLR)

private def cover2RLRRLRLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (55 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-59 / 192) true))
                  (Tree.witness (-1) true))))
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (-1) true)))))
          (Tree.witness (35 / 64) false)))
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-1) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.witness (107 / 192) false)
                (Tree.witness (-5 / 16) true)))
            (Tree.witness (-65 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) false)
          (Tree.split
            (Tree.witness (1 / 192) false)
            (Tree.witness (25000000 / 5300587) false)))
        (Tree.split
          (Tree.witness (-96 / 95) true)
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.witness (48 / 11) false))
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.witness (25000000 / 5300587) false)))))
      (Tree.split
        (Tree.witness (1 / 192) false)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (0) false)
                  (Tree.witness (55 / 96) false))
                (Tree.witness (1 / 96) false))
              (Tree.witness (192 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (35 / 64) false)))
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (1 / 192) false)
                      (Tree.witness (-11 / 32) true)))))
              (Tree.witness (48 / 11) false)))))))

private theorem cover2RLRRLRLLRLLLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-3 / 4)⟩ : Box) 0 cover2RLRRLRLLRLLLLLLTree (by decide +kernel)

private def cover2RLRRLRLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.witness (25000000 / 5300587) false))
            (Tree.witness (25000000 / 5300587) false))
          (Tree.witness (-11 / 32) true)))
      (Tree.witness (-31 / 96) true))
    (Tree.witness (32 / 7) false))

private theorem cover2RLRRLRLLRLLLLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2RLRRLRLLRLLLLLRTree (by decide +kernel)


private theorem cover2RLRRLRLLRLLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RLRRLRLLRLLLLLL) (hr.symm ▸ cover2RLRRLRLLRLLLLLR)

private def cover2RLRRLRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31 / 96) true)
      (Tree.split
        (Tree.witness (55 / 96) false)
        (Tree.split
          (Tree.witness (-1 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (107 / 192) false)
                (Tree.witness (1 / 192) false))
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.split
                  (Tree.witness (107 / 192) false)
                  (Tree.witness (-1 / 96) false))))
            (Tree.witness (35 / 64) false)))))
    (Tree.split
      (Tree.witness (-35 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (103 / 192) false)
              (Tree.witness (25000000 / 5300587) false))
            (Tree.witness (-1 / 3) true)))
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.witness (48 / 11) false))
              (Tree.witness (25000000 / 5300587) false))
            (Tree.witness (-23 / 64) true))))))

private theorem cover2RLRRLRLLRLLLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2)⟩ : Box) 4 cover2RLRRLRLLRLLLLRTree (by decide +kernel)


private theorem cover2RLRRLRLLRLLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RLRRLRLLRLLLLL) (hr.symm ▸ cover2RLRRLRLLRLLLLR)

private def cover2RLRRLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (17 / 32) false))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (9 / 16) false))
            (Tree.witness (-1) true)))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.witness (-61 / 192) true))
            (Tree.witness (-192 / 191) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.witness (-1 / 3) true))
            (Tree.witness (-192 / 191) true)))
        (Tree.witness (-192 / 185) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 32) false)
        (Tree.split
          (Tree.witness (17 / 32) false)
          (Tree.split
            (Tree.witness (9 / 16) false)
            (Tree.witness (-64 / 63) true))))
      (Tree.split
        (Tree.witness (-1 / 3) true)
        (Tree.split
          (Tree.witness (33 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (96 / 25) false))
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (192 / 41) false)))
              (Tree.witness (33 / 64) false))
            (Tree.witness (-16 / 15) true))))))

private theorem cover2RLRRLRLLRLLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 3 cover2RLRRLRLLRLLLRTree (by decide +kernel)


private theorem cover2RLRRLRLLRLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RLRRLRLLRLLLL) (hr.symm ▸ cover2RLRRLRLLRLLLR)

private def cover2RLRRLRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-63 / 64) true))
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))))
              (Tree.split
                (Tree.witness (1 / 64) false)
                (Tree.witness (-11 / 32) true))))
          (Tree.witness (1 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 64) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (0) false)))
          (Tree.witness (-1 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 48) true)
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true)))
                (Tree.witness (-23 / 64) true))
              (Tree.witness (-71 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.witness (-71 / 192) true))
            (Tree.split
              (Tree.witness (32 / 7) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (48 / 11) false))
                (Tree.witness (25000000 / 5300587) false))))
          (Tree.split
            (Tree.witness (-1 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) false)
                    (Tree.witness (-64 / 63) true))
                  (Tree.witness (25000000 / 5300587) false)))
              (Tree.witness (-1 / 64) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.witness (-1 / 48) false))
        (Tree.witness (-1 / 64) false))
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.witness (-67 / 192) true)
          (Tree.witness (-7 / 192) false)))))

private theorem cover2RLRRLRLLRLLRL : Exterior true false true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 3 cover2RLRRLRLLRLLRLTree (by decide +kernel)

private def cover2RLRRLRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 191) true)
            (Tree.witness (-65 / 192) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-35 / 96) true)))
          (Tree.witness (-1) true)))
      (Tree.witness (-192 / 187) true)))

private theorem cover2RLRRLRLLRLLRRL : Exterior true false true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2RLRRLRLLRLLRRLTree (by decide +kernel)

private def cover2RLRRLRLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 16) false)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (101 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.witness (0) false)))
            (Tree.split
              (Tree.witness (0) false)
              (Tree.witness (-17 / 48) true)))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.witness (-1) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 16) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (107 / 192) false)
                  (Tree.split
                    (Tree.witness (-1 / 96) false)
                    (Tree.witness (-1) true)))
                (Tree.witness (-96 / 95) true)))
            (Tree.split
              (Tree.witness (109 / 192) false)
              (Tree.split
                (Tree.witness (13 / 24) false)
                (Tree.split
                  (Tree.witness (103 / 192) false)
                  (Tree.witness (-1 / 96) false)))))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (-1 / 96) false)
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.witness (-11 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.witness (-96 / 91) true))
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (192 / 49) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.split
                  (Tree.witness (17 / 32) false)
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.split
                      (Tree.witness (-96 / 95) true)
                      (Tree.witness (17 / 32) false)))))
              (Tree.witness (-35 / 96) true)))
          (Tree.witness (-192 / 181) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.witness (-1) true))
                  (Tree.witness (-1 / 48) false))
                (Tree.witness (-1 / 96) false))
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.witness (-192 / 179) true)))
            (Tree.split
              (Tree.witness (-1 / 64) false)
              (Tree.witness (-3 / 8) true)))
          (Tree.witness (-192 / 185) true)))))

private theorem cover2RLRRLRLLRLLRRR : Exterior true false true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (3 / 4), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (3 / 4), (1), (-1), (-1 / 2)⟩ : Box) 4 cover2RLRRLRLLRLLRRRTree (by decide +kernel)


private theorem cover2RLRRLRLLRLLRR : Exterior true false true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (3 / 4), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RLRRLRLLRLLRRL) (hr.symm ▸ cover2RLRRLRLLRLLRRR)


private theorem cover2RLRRLRLLRLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RLRRLRLLRLLRL) (hr.symm ▸ cover2RLRRLRLLRLLRR)


private theorem cover2RLRRLRLLRLL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RLRRLRLLRLLL) (hr.symm ▸ cover2RLRRLRLLRLLR)

private def cover2RLRRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 64) false)
                (Tree.witness (64 / 17) false))
              (Tree.split
                (Tree.witness (-1 / 32) false)
                (Tree.split
                  (Tree.witness (4) false)
                  (Tree.witness (-1 / 96) false))))
            (Tree.witness (4) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.split
                (Tree.witness (-7 / 192) false)
                (Tree.witness (96 / 23) false)))
            (Tree.witness (25000000 / 5300587) false))))
      (Tree.split
        (Tree.witness (-64 / 63) true)
        (Tree.witness (24 / 7) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.split
                (Tree.witness (-1 / 24) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (-1 / 32) false))))
            (Tree.witness (25000000 / 5300587) false)))
        (Tree.split
          (Tree.witness (-1 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.split
                  (Tree.witness (64 / 15) false)
                  (Tree.witness (-7 / 192) false)))
              (Tree.witness (-1 / 24) false))
            (Tree.witness (-1 / 32) false))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 7) false)
              (Tree.split
                (Tree.witness (-1 / 64) false)
                (Tree.witness (-1) true)))
            (Tree.witness (32 / 9) false))
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 7) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 185) true)
                  (Tree.witness (-1 / 48) false))
                (Tree.witness (-96 / 95) true)))
            (Tree.witness (192 / 53) false))))))

private theorem cover2RLRRLRLLRLR : Exterior true false true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover2RLRRLRLLRLRTree (by decide +kernel)


private theorem cover2RLRRLRLLRL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLRRLRLLRLL) (hr.symm ▸ cover2RLRRLRLLRLR)

private def cover2RLRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) false)
          (Tree.witness (-3 / 8) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (-12 / 11) true))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (-192 / 175) true)))
              (Tree.witness (25000000 / 5300587) false))
            (Tree.witness (25000000 / 5300587) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (31 / 64) false))
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.witness (-12 / 11) true)
                    (Tree.witness (-17 / 48) true)))))
            (Tree.witness (25000000 / 5300587) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.witness (25000000 / 5300587) false))
            (Tree.witness (25000000 / 5300587) false))
          (Tree.witness (-77 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) false)
                    (Tree.witness (-73 / 192) true))
                  (Tree.witness (-192 / 175) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 185) true)
                      (Tree.witness (25000000 / 5300587) false))
                    (Tree.witness (-37 / 96) true))
                  (Tree.witness (-96 / 89) true)))
              (Tree.split
                (Tree.witness (48 / 11) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) false)
                    (Tree.split
                      (Tree.witness (-192 / 181) true)
                      (Tree.witness (25000000 / 5300587) false)))
                  (Tree.witness (-192 / 185) true))))
            (Tree.witness (25000000 / 5300587) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.witness (-12 / 11) true)
                    (Tree.witness (-71 / 192) true)))
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.split
                    (Tree.witness (-64 / 59) true)
                    (Tree.witness (-73 / 192) true)))))
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.witness (25000000 / 5300587) false))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) false)
      (Tree.split
        (Tree.witness (192 / 41) false)
        (Tree.witness (192 / 55) false))))

private theorem cover2RLRRLRLLRR : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 cover2RLRRLRLLRRTree (by decide +kernel)


private theorem cover2RLRRLRLLR : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLRRLRLLRL) (hr.symm ▸ cover2RLRRLRLLRR)


private theorem cover2RLRRLRLL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLRRLRLLL) (hr.symm ▸ cover2RLRRLRLLR)

private def cover2RLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-12 / 11) true)
    (Tree.split
      (Tree.witness (-96 / 91) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 55) true)
              (Tree.split
                (Tree.witness (-64 / 57) true)
                (Tree.split
                  (Tree.witness (7 / 16) false)
                  (Tree.witness (-32 / 27) true))))
            (Tree.witness (-64 / 57) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 31) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) false)
                      (Tree.witness (-192 / 175) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) false)
                        (Tree.split
                          (Tree.witness (-37 / 96) true)
                          (Tree.witness (25000000 / 5300587) false)))
                      (Tree.witness (-12 / 11) true)))
                  (Tree.witness (-32 / 29) true)))
              (Tree.split
                (Tree.witness (-96 / 85) true)
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.split
                    (Tree.witness (-96 / 79) true)
                    (Tree.split
                      (Tree.witness (192 / 47) false)
                      (Tree.witness (-64 / 57) true))))))
            (Tree.witness (-96 / 85) true)))
        (Tree.witness (-96 / 83) true))))

private theorem cover2RLRRLRLR : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover2RLRRLRLRTree (by decide +kernel)


private theorem cover2RLRRLRL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLRRLRLL) (hr.symm ▸ cover2RLRRLRLR)

private def cover2RLRRLRRLLLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1 / 64) false))
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.witness (-1 / 192) false)
                  (Tree.witness (-1) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1 / 32) false))
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true)))))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true))
    (Tree.witness (-1) true))

private theorem cover2RLRRLRRLLL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover2RLRRLRRLLLTree (by decide +kernel)

private def cover2RLRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-6) true)
        (Tree.split
          (Tree.witness (-96 / 17) true)
          (Tree.split
            (Tree.witness (-192 / 191) true)
            (Tree.witness (-32 / 5) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-6) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1 / 24) false))
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1 / 16) false))
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 5) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-85 / 192) true)
                          (Tree.witness (-1 / 16) false))
                        (Tree.witness (-1 / 16) false))
                      (Tree.witness (-15 / 32) true)))
                  (Tree.witness (-192 / 85) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 5) true)
                    (Tree.split
                      (Tree.witness (-5 / 64) false)
                      (Tree.witness (25000000 / 5300587) false)))
                  (Tree.witness (-192 / 187) true))))))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-8) true)))))
    (Tree.split
      (Tree.witness (-64 / 9) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 11) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (25000000 / 5300587) false))))
        (Tree.witness (-1) true))))

private theorem cover2RLRRLRRLLR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2RLRRLRRLLRTree (by decide +kernel)


private theorem cover2RLRRLRRLL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLRRLRRLLL) (hr.symm ▸ cover2RLRRLRRLLR)

private def cover2RLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.split
                        (Tree.witness (-3 / 8) true)
                        (Tree.witness (-1 / 64) false)))
                    (Tree.witness (-17 / 48) true)))
                (Tree.witness (-1 / 32) false))
              (Tree.witness (-5 / 192) false)))
          (Tree.witness (-7 / 192) false))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (1 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 64) false)
                      (Tree.witness (-37 / 96) true))
                    (Tree.witness (-73 / 192) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-37 / 96) true))))
                (Tree.split
                  (Tree.witness (-7 / 192) false)
                  (Tree.witness (-1) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 32) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1 / 32) false))))))
      (Tree.split
        (Tree.witness (-1 / 24) false)
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 32) false)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 24) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1 / 64) false)))))
      (Tree.witness (-5 / 192) false)))

private theorem cover2RLRRLRRLRL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 cover2RLRRLRRLRLTree (by decide +kernel)

private def cover2RLRRLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (-1 / 32) false))
                (Tree.witness (-13 / 32) true))
              (Tree.witness (-79 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) false)
                    (Tree.witness (-5 / 192) false))
                  (Tree.witness (25000000 / 5300587) false))
                (Tree.witness (25000000 / 5300587) false))
              (Tree.witness (-37 / 96) true)))
          (Tree.split
            (Tree.witness (-1 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-32 / 5) true))
              (Tree.witness (-11 / 192) false)))))
      (Tree.split
        (Tree.witness (-7 / 16) true)
        (Tree.witness (25000000 / 5300587) false)))
    (Tree.witness (-79 / 192) true))

private theorem cover2RLRRLRRLRRLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 cover2RLRRLRRLRRLLLTree (by decide +kernel)

private def cover2RLRRLRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-32 / 5) true))
              (Tree.witness (-37 / 96) true))
            (Tree.witness (-24 / 23) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-13 / 32) true)))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 187) true)
              (Tree.split
                (Tree.witness (-64 / 63) true)
                (Tree.witness (192 / 43) false)))
            (Tree.witness (-96 / 95) true))
          (Tree.witness (-32 / 31) true)))
      (Tree.witness (-8) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.split
            (Tree.witness (-13 / 32) true)
            (Tree.split
              (Tree.witness (-96 / 91) true)
              (Tree.witness (-77 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (-64 / 59) true))
                (Tree.witness (-79 / 192) true))
              (Tree.witness (-13 / 32) true))
            (Tree.split
              (Tree.witness (-96 / 91) true)
              (Tree.split
                (Tree.witness (-64 / 61) true)
                (Tree.witness (-79 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 96) false)
                (Tree.witness (-77 / 192) true))
              (Tree.witness (-25 / 64) true))
            (Tree.witness (-192 / 181) true))))
      (Tree.split
        (Tree.witness (-7 / 16) true)
        (Tree.split
          (Tree.witness (-79 / 192) true)
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.witness (-7 / 16) true))
              (Tree.witness (-7 / 16) true)))))))

private theorem cover2RLRRLRRLRRLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 cover2RLRRLRRLRRLLRTree (by decide +kernel)


private theorem cover2RLRRLRRLRRLL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLRRLRRLRRLLL) (hr.symm ▸ cover2RLRRLRRLRRLLR)

private def cover2RLRRLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 12) true)
                    (Tree.witness (-1) true))
                  (Tree.witness (-3 / 64) false)))
              (Tree.witness (-1 / 16) false)))
          (Tree.witness (-1 / 16) false))
        (Tree.witness (-11 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.witness (-192 / 25) true))
              (Tree.witness (-43 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.split
              (Tree.witness (-192 / 29) true)
              (Tree.witness (-7 / 16) true)))
          (Tree.split
            (Tree.witness (-3 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-192 / 25) true))
              (Tree.witness (-1 / 12) false))))))
    (Tree.split
      (Tree.witness (-5 / 64) false)
      (Tree.witness (-11 / 24) true)))

private theorem cover2RLRRLRRLRRLRL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 cover2RLRRLRRLRRLRLTree (by decide +kernel)

private def cover2RLRRLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 9) true)
              (Tree.witness (-5 / 12) true))
            (Tree.split
              (Tree.witness (-24 / 23) true)
              (Tree.split
                (Tree.witness (-96 / 95) true)
                (Tree.witness (-192 / 83) false))))
          (Tree.witness (-192 / 85) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 173) true)
              (Tree.split
                (Tree.witness (-24 / 23) true)
                (Tree.witness (-96 / 13) true)))
            (Tree.witness (-96 / 91) true))
          (Tree.witness (-96 / 91) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 64) false)
            (Tree.witness (-32 / 31) true))
          (Tree.witness (-192 / 187) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 96) false)
            (Tree.witness (-1) true))
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 179) true)
              (Tree.split
                (Tree.witness (-32 / 31) true)
                (Tree.witness (-23 / 48) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 12) true)
            (Tree.split
              (Tree.witness (-192 / 173) true)
              (Tree.split
                (Tree.witness (-16 / 15) true)
                (Tree.witness (-89 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 192) false)
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.witness (-1 / 12) false)))
              (Tree.witness (-19 / 192) false))
            (Tree.witness (-192 / 179) true))))))

private theorem cover2RLRRLRRLRRLRR : Exterior true false true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 cover2RLRRLRRLRRLRRTree (by decide +kernel)


private theorem cover2RLRRLRRLRRLR : Exterior true false true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLRRLRRLRRLRL) (hr.symm ▸ cover2RLRRLRRLRRLRR)


private theorem cover2RLRRLRRLRRL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLRRLRRLRRLL) (hr.symm ▸ cover2RLRRLRRLRRLR)

private def cover2RLRRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.witness (-1 / 24) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.witness (-5 / 96) false)))
          (Tree.witness (25000000 / 5300587) false))
        (Tree.split
          (Tree.witness (-1 / 16) false)
          (Tree.witness (25000000 / 5300587) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 91) true)
          (Tree.witness (25000000 / 5300587) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 32) false)
                    (Tree.witness (25000000 / 5300587) false))
                  (Tree.split
                    (Tree.witness (-5 / 96) false)
                    (Tree.witness (-13 / 32) true)))
                (Tree.witness (-192 / 179) true))
              (Tree.split
                (Tree.witness (-11 / 192) false)
                (Tree.witness (-32 / 31) true)))
            (Tree.split
              (Tree.witness (32 / 9) false)
              (Tree.witness (-48 / 43) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) false)
              (Tree.split
                (Tree.witness (64 / 15) false)
                (Tree.split
                  (Tree.witness (-192 / 169) true)
                  (Tree.split
                    (Tree.witness (-192 / 175) true)
                    (Tree.witness (25000000 / 5300587) false)))))
            (Tree.witness (48 / 11) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.split
                (Tree.witness (-5 / 48) false)
                (Tree.split
                  (Tree.witness (-16 / 15) true)
                  (Tree.witness (-5 / 48) false))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.witness (-17 / 192) false))))
        (Tree.witness (-3 / 32) false))
      (Tree.split
        (Tree.witness (-96 / 85) true)
        (Tree.split
          (Tree.witness (-11 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 64) false)
                    (Tree.witness (25000000 / 5300587) false))
                  (Tree.witness (-1 / 12) false))
                (Tree.witness (-64 / 57) true))
              (Tree.split
                (Tree.witness (-3 / 32) false)
                (Tree.witness (-64 / 61) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) false)
                  (Tree.witness (-19 / 192) false))
                (Tree.witness (-192 / 175) true))
              (Tree.witness (-192 / 173) true)))))))

private theorem cover2RLRRLRRLRRR : Exterior true false true (⟨(3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 cover2RLRRLRRLRRRTree (by decide +kernel)


private theorem cover2RLRRLRRLRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RLRRLRRLRRL) (hr.symm ▸ cover2RLRRLRRLRRR)


private theorem cover2RLRRLRRLR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLRRLRRLRL) (hr.symm ▸ cover2RLRRLRRLRR)


private theorem cover2RLRRLRRL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLRRLRRLL) (hr.symm ▸ cover2RLRRLRRLR)

private def cover2RLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 185) true)
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 167) true)
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 57) true)
                        (Tree.witness (-5 / 12) true))
                      (Tree.witness (-192 / 173) true))
                    (Tree.witness (-192 / 169) true)))))
            (Tree.witness (-192 / 173) true))
          (Tree.witness (-192 / 167) true))
        (Tree.witness (-96 / 85) true))))

private theorem cover2RLRRLRRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover2RLRRLRRRTree (by decide +kernel)


private theorem cover2RLRRLRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLRRLRRL) (hr.symm ▸ cover2RLRRLRRR)


private theorem cover2RLRRLR : Exterior true false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLRRLRL) (hr.symm ▸ cover2RLRRLRR)

public theorem cover2RLRRLR_checked : Exterior true false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := cover2RLRRLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLLTree : Tree :=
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
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-48 / 37) false)
                            (Tree.split
                              (Tree.witness (29 / 192) false)
                              (Tree.witness (25000000 / 5300587) true)))
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false)))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (29 / 192) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 149) false)
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-48 / 37) false)))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (29 / 192) false)
                          (Tree.split
                            (Tree.witness (32 / 7) true)
                            (Tree.witness (29 / 192) false))))))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (29 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRLTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (29 / 192) false))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-119 / 192) true))))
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
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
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
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (29 / 192) false))
                    (Tree.witness (-48 / 37) false)))
                (Tree.witness (29 / 192) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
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
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false))))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-17 / 64) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-192 / 149) false)))
      (Tree.witness (29 / 192) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRLTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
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
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (32 / 7) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (192 / 41) true))))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-5 / 8) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-48 / 37) false))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (192 / 41) true)))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-48 / 37) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (192 / 41) true))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-192 / 149) false)))))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (192 / 41) true))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false)))
              (Tree.witness (29 / 192) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.witness (192 / 41) true))
          (Tree.witness (29 / 192) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (29 / 192) false))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (192 / 41) true)))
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
              (Tree.witness (29 / 192) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (192 / 41) true))
    (Tree.split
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
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (192 / 41) true))
            (Tree.witness (29 / 192) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (157 / 256), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (157 / 256), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (157 / 256), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.witness (-119 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (32 / 7) true))))
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-48 / 37) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))))))
        (Tree.split
          (Tree.witness (-48 / 37) false)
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-48 / 37) false)))))))
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-48 / 37) false)))
                (Tree.witness (29 / 192) false)))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (32 / 7) true))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-119 / 192) true)))
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.witness (-119 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (29 / 192) false))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true)))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-17 / 64) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLLL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (39 / 64), (313 / 512), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (39 / 64), (313 / 512), (71 / 256), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (29 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (29 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (29 / 192) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-17 / 64) true))
            (Tree.witness (29 / 192) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (313 / 512), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (313 / 512), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 3 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (39 / 64), (313 / 512), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 3 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (313 / 512), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-119 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-59 / 96) true))))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-119 / 192) true))))))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-59 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true))))
            (Tree.witness (-119 / 192) true)))))
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (29 / 192) false))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true)))
              (Tree.witness (29 / 192) false))
            (Tree.witness (-119 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (271 / 512), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (271 / 512), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (271 / 512), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (-119 / 192) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (29 / 192) false)))
            (Tree.witness (32 / 7) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-119 / 192) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-119 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (29 / 192) false))
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (32 / 7) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (29 / 192) false))))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (29 / 192) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (29 / 192) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-119 / 192) true))))
            (Tree.witness (29 / 192) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (157 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (157 / 256), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (29 / 192) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))))
      (Tree.split
        (Tree.witness (-119 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (29 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-48 / 37) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-48 / 37) false)
                          (Tree.witness (29 / 192) false)))
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (29 / 192) false)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-48 / 37) false)))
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
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-48 / 37) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-48 / 37) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (79 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (79 / 128), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRRRR

end CFM.Six.PhaseCover
