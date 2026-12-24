module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-3 / 8) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 15) true)
                (Tree.witness (-3 / 8) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-96 / 23) true)
                (Tree.witness (-31 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.witness (5 / 192) false))
                  (Tree.witness (-71 / 192) true))
                (Tree.witness (-19 / 48) true))
              (Tree.split
                (Tree.witness (-64 / 15) true)
                (Tree.witness (-31 / 96) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.split
                (Tree.witness (-96 / 19) true)
                (Tree.witness (-5 / 12) true)))
            (Tree.witness (-73 / 192) true))
          (Tree.split
            (Tree.witness (96 / 13) false)
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.split
                (Tree.witness (-96 / 19) true)
                (Tree.witness (-13 / 32) true))))))
      (Tree.witness (-3 / 8) true)))

private theorem cover2RLLRLLL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover2RLLRLLLTree (by decide +kernel)

private def cover2RLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-73 / 192) true)
        (Tree.witness (-1 / 96) false))
      (Tree.witness (-29 / 64) true))
    (Tree.witness (-11 / 24) true))

private theorem cover2RLLRLLRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover2RLLRLLRLTree (by decide +kernel)

private def cover2RLLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-71 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-192 / 113) false))
            (Tree.split
              (Tree.witness (-32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 19) false)
                  (Tree.witness (-71 / 192) true))
                (Tree.witness (-192 / 113) false))))
          (Tree.witness (-24 / 5) true))
        (Tree.witness (-35 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.witness (-192 / 113) false)))
            (Tree.witness (0) false))
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.split
                  (Tree.witness (-16 / 9) false)
                  (Tree.witness (-13 / 32) true))))))
        (Tree.witness (-77 / 192) true))
      (Tree.split
        (Tree.witness (-96 / 53) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (-12 / 7) false)))
            (Tree.witness (0) false))
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.witness (-24 / 13) false))))))))

private theorem cover2RLLRLLRRLLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2RLLRLLRRLLLTree (by decide +kernel)

private def cover2RLLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 192) false)
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.witness (1 / 192) false)))
        (Tree.witness (-19 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-4) true)
                  (Tree.witness (-17 / 48) true))
                (Tree.witness (-32 / 7) true))
              (Tree.split
                (Tree.witness (1 / 48) false)
                (Tree.witness (-181 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 64) false)
                (Tree.witness (-61 / 64) true))
              (Tree.split
                (Tree.witness (-1 / 192) false)
                (Tree.witness (-1) true))))
          (Tree.split
            (Tree.witness (-96 / 19) true)
            (Tree.split
              (Tree.witness (-48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 15) true)
                  (Tree.witness (-1 / 48) false))
                (Tree.witness (-192 / 41) true)))))
        (Tree.split
          (Tree.witness (1 / 96) false)
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.witness (1 / 96) false)))))
    (Tree.split
      (Tree.witness (-1 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (0) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 17) false)
                  (Tree.witness (-1 / 64) false))
                (Tree.witness (-96 / 53) false))
              (Tree.witness (-32 / 17) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 192) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))))
        (Tree.witness (-1 / 64) false))))

private theorem cover2RLLRLLRRLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2RLLRLLRRLLRTree (by decide +kernel)


private theorem cover2RLLRLLRRLL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLLRLLRRLLL) (hr.symm ▸ cover2RLLRLLRRLLR)

private def cover2RLLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-89 / 192) true)
      (Tree.split
        (Tree.witness (-16 / 3) true)
        (Tree.witness (-29 / 64) true)))
    (Tree.split
      (Tree.witness (-29 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 103) false)
            (Tree.split
              (Tree.witness (-192 / 37) true)
              (Tree.witness (-32 / 17) false)))
          (Tree.witness (-192 / 29) true))
        (Tree.witness (-41 / 96) true))))

private theorem cover2RLLRLLRRLRL : Exterior true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover2RLLRLLRRLRLTree (by decide +kernel)

private def cover2RLLRLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-83 / 192) true)
    (Tree.split
      (Tree.witness (-192 / 35) true)
      (Tree.witness (-5 / 12) true)))

private theorem cover2RLLRLLRRLRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2RLLRLLRRLRRLTree (by decide +kernel)

private def cover2RLLRLLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 192) false)
                (Tree.witness (-47 / 96) true))
              (Tree.witness (-11 / 24) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 192) false)
                (Tree.witness (-91 / 192) true))
              (Tree.witness (-29 / 64) true)))
          (Tree.witness (-1 / 48) false)))
      (Tree.witness (-25 / 48) true))
    (Tree.witness (-89 / 192) true))

private theorem cover2RLLRLLRRLRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2RLLRLLRRLRRRLTree (by decide +kernel)

private def cover2RLLRLLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 13) true)
              (Tree.witness (-85 / 192) true))
            (Tree.witness (-192 / 97) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 49) false)
              (Tree.split
                (Tree.witness (-1 / 48) false)
                (Tree.witness (-89 / 192) true)))
            (Tree.witness (-192 / 103) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 13) true)
              (Tree.split
                (Tree.witness (-1 / 32) false)
                (Tree.witness (-29 / 64) true)))
            (Tree.witness (-192 / 37) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 37) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-63 / 64) true)
                        (Tree.witness (-29 / 64) true))
                      (Tree.witness (-1) true)))
                  (Tree.split
                    (Tree.witness (-192 / 37) true)
                    (Tree.witness (-1) true))))
              (Tree.witness (-7 / 192) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-48 / 25) false)
                  (Tree.witness (-1) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-6) true)
          (Tree.split
            (Tree.witness (-33 / 64) true)
            (Tree.witness (-192 / 31) true)))
        (Tree.split
          (Tree.witness (-6) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 31) true)
                (Tree.witness (-109 / 192) true))
              (Tree.witness (-95 / 192) true))
            (Tree.witness (-192 / 31) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.split
              (Tree.witness (-96 / 49) false)
              (Tree.witness (-43 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 192) false)
                (Tree.witness (-85 / 192) true))
              (Tree.witness (-85 / 192) true)))
          (Tree.witness (-1 / 24) false)))
      (Tree.witness (-15 / 32) true)))

private theorem cover2RLLRLLRRLRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2RLLRLLRRLRRRRTree (by decide +kernel)


private theorem cover2RLLRLLRRLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLLRLLRRLRRRL) (hr.symm ▸ cover2RLLRLLRRLRRRR)


private theorem cover2RLLRLLRRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLLRLLRRLRRL) (hr.symm ▸ cover2RLLRLLRRLRRR)


private theorem cover2RLLRLLRRLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RLLRLLRRLRL) (hr.symm ▸ cover2RLLRLLRRLRR)


private theorem cover2RLLRLLRRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLLRLLRRLL) (hr.symm ▸ cover2RLLRLLRRLR)

private def cover2RLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25 / 64) true)
      (Tree.witness (-5 / 192) false))
    (Tree.witness (-11 / 24) true))

private theorem cover2RLLRLLRRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2RLLRLLRRRTree (by decide +kernel)


private theorem cover2RLLRLLRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLLRLLRRL) (hr.symm ▸ cover2RLLRLLRRR)


private theorem cover2RLLRLLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLLRLLRL) (hr.symm ▸ cover2RLLRLLRR)


private theorem cover2RLLRLL : Exterior true false true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLLRLLL) (hr.symm ▸ cover2RLLRLLR)

private def cover2RLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 192) false)
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.witness (48 / 5) false)))
      (Tree.witness (-19 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 13) false)
                (Tree.witness (-11 / 32) true))
              (Tree.split
                (Tree.witness (-192 / 47) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 29) false)
                      (Tree.split
                        (Tree.witness (-65 / 192) true)
                        (Tree.split
                          (Tree.witness (192 / 25) false)
                          (Tree.witness (-1 / 3) true))))
                    (Tree.witness (96 / 13) false))
                  (Tree.witness (192 / 23) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 192) false)
                  (Tree.witness (12) false))
                (Tree.witness (-17 / 48) true))
              (Tree.split
                (Tree.witness (-96 / 23) true)
                (Tree.split
                  (Tree.witness (1 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 7) false)
                      (Tree.split
                        (Tree.witness (-37 / 96) true)
                        (Tree.split
                          (Tree.witness (-192 / 43) true)
                          (Tree.witness (-73 / 192) true))))
                    (Tree.witness (48 / 7) false))))))
          (Tree.split
            (Tree.witness (96 / 11) false)
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.split
                (Tree.witness (-4) true)
                (Tree.split
                  (Tree.witness (-1 / 96) false)
                  (Tree.witness (25000000 / 5300587) false))))))
        (Tree.witness (8) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (0) false)
                  (Tree.witness (-23 / 64) true))
                (Tree.witness (-35 / 96) true)))
            (Tree.witness (-5 / 192) false))
          (Tree.witness (-1 / 192) false))
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.witness (8) false)
            (Tree.witness (-71 / 192) true))))))

private theorem cover2RLLRLRL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover2RLLRLRLTree (by decide +kernel)

private def cover2RLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 96) true)
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 192) false)
                (Tree.witness (-31 / 64) true))
              (Tree.witness (-29 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 32) true)
            (Tree.split
              (Tree.witness (192 / 17) false)
              (Tree.witness (-7 / 16) true)))
          (Tree.witness (-1 / 24) false))))
    (Tree.witness (-71 / 192) true))

private theorem cover2RLLRLRRL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover2RLLRLRRLTree (by decide +kernel)

private def cover2RLLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 7) true)
                (Tree.witness (-63 / 64) true))
              (Tree.witness (1 / 64) false))
            (Tree.witness (-24 / 5) true))
          (Tree.witness (-1 / 48) false)))
      (Tree.split
        (Tree.witness (-1 / 24) false)
        (Tree.split
          (Tree.witness (-95 / 96) true)
          (Tree.witness (-1 / 24) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-63 / 64) true)
            (Tree.witness (-48 / 11) true))
          (Tree.witness (-7 / 192) false)))
      (Tree.witness (-5 / 192) false)))

private theorem cover2RLLRLRRRLL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover2RLLRLRRRLLTree (by decide +kernel)

private def cover2RLLRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 5) false)
        (Tree.witness (-7 / 16) true))
      (Tree.split
        (Tree.witness (-192 / 35) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 37) true)
                  (Tree.witness (-41 / 96) true))))
            (Tree.split
              (Tree.witness (192 / 25) false)
              (Tree.witness (-7 / 192) false)))
          (Tree.witness (25000000 / 5300587) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 32) false)
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.witness (64 / 7) false)))
        (Tree.witness (-11 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 13) true)
                  (Tree.witness (-1 / 24) false))
                (Tree.witness (-96 / 19) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 37) true)
                        (Tree.witness (-1) true))
                      (Tree.witness (-1) true)))
                  (Tree.witness (-1 / 16) false))
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (-192 / 37) true)
              (Tree.split
                (Tree.witness (-3 / 64) false)
                (Tree.witness (-1) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-6) true)
              (Tree.split
                (Tree.witness (64 / 9) false)
                (Tree.witness (-192 / 31) true)))
            (Tree.witness (192 / 25) false)))
        (Tree.split
          (Tree.witness (-3 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 64) false)
                    (Tree.witness (-1 / 2) true))
                  (Tree.witness (-23 / 48) true))))
            (Tree.split
              (Tree.witness (48 / 7) false)
              (Tree.split
                (Tree.witness (-1 / 12) false)
                (Tree.split
                  (Tree.witness (192 / 29) false)
                  (Tree.witness (-17 / 192) false)))))))))

private theorem cover2RLLRLRRRLRL : Exterior true false true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover2RLLRLRRRLRLTree (by decide +kernel)

private def cover2RLLRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 9) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 16) false)
          (Tree.witness (48 / 5) false))
        (Tree.witness (-17 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 19) true)
              (Tree.witness (-1) true))
            (Tree.witness (96 / 13) false))
          (Tree.witness (192 / 23) false))
        (Tree.split
          (Tree.witness (-7 / 96) false)
          (Tree.witness (32 / 5) false)))))

private theorem cover2RLLRLRRRLRR : Exterior true false true (⟨(3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover2RLLRLRRRLRRTree (by decide +kernel)


private theorem cover2RLLRLRRRLR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RLLRLRRRLRL) (hr.symm ▸ cover2RLLRLRRRLRR)


private theorem cover2RLLRLRRRL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLLRLRRRLL) (hr.symm ▸ cover2RLLRLRRRLR)

private def cover2RLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-3 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 16) true)
        (Tree.witness (-7 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 96) false)
              (Tree.witness (25000000 / 5300587) false))
            (Tree.witness (-43 / 96) true)))
        (Tree.witness (-19 / 192) false))))

private theorem cover2RLLRLRRRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2RLLRLRRRRTree (by decide +kernel)


private theorem cover2RLLRLRRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLLRLRRRL) (hr.symm ▸ cover2RLLRLRRRR)


private theorem cover2RLLRLRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLLRLRRL) (hr.symm ▸ cover2RLLRLRRR)


private theorem cover2RLLRLR : Exterior true false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLLRLRL) (hr.symm ▸ cover2RLLRLRR)


private theorem cover2RLLRL : Exterior true false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2RLLRLL) (hr.symm ▸ cover2RLLRLR)

private def cover2RLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-47 / 96) true)
            (Tree.witness (-49 / 96) true))
          (Tree.witness (-33 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 31) false)
                (Tree.witness (-1 / 2) true))
              (Tree.witness (25000000 / 5300587) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) false)
                (Tree.witness (-37 / 64) true))
              (Tree.witness (25000000 / 5300587) false)))
          (Tree.witness (-97 / 192) true)))
      (Tree.witness (-33 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 19) false)
          (Tree.witness (-23 / 48) true))
        (Tree.witness (25000000 / 5300587) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.witness (-49 / 96) true))
          (Tree.witness (-33 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) false)
                (Tree.split
                  (Tree.witness (-35 / 64) true)
                  (Tree.witness (64 / 11) false)))
              (Tree.witness (192 / 31) false))
            (Tree.witness (-53 / 96) true))
          (Tree.witness (-1 / 2) true)))))

private theorem cover2RLLRR : Exterior true false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 cover2RLLRRTree (by decide +kernel)


private theorem cover2RLLR : Exterior true false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover2RLLRL) (hr.symm ▸ cover2RLLRR)

public theorem cover2RLLR_checked : Exterior true false true (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover2RLLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLLLTree : Tree :=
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
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 25) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-32 / 25) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))))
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

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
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
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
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
                            (Tree.witness (-60607241 / 100000000) true))
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-29 / 48) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (-60607241 / 100000000) true))))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRRTree : Tree :=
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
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
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (25000000 / 5300587) true)))
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (25000000 / 5300587) true))))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLLTree : Tree :=
  (Tree.split
    Tree.localLeaf
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRRTree : Tree :=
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
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLRTree : Tree :=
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
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-60607241 / 100000000) true))
                          (Tree.witness (15679283 / 100000000) false))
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
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLRLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))))))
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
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
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (25000000 / 5300587) true))))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (25000000 / 5300587) true))))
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
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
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
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRR_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRR
private def cover5LLRRRRRRRLRLLLRLRLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 149) false))))))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))))))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 96) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-25 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.witness (-48 / 37) false)))
          (Tree.witness (15679283 / 100000000) false))))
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
                      (Tree.witness (-48 / 37) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false)))))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-48 / 37) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true)))))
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
                (Tree.witness (-64 / 49) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (25000000 / 5300587) true)))))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-49 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-64 / 49) false)))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-64 / 49) false)))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (-64 / 49) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-48 / 37) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-25 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-64 / 49) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLRTree : Tree :=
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
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-48 / 37) false))))))
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.witness (-96 / 73) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-64 / 49) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-64 / 49) false))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-64 / 49) false))
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (32 / 7) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (32 / 7) true))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (192 / 41) true))))
              (Tree.witness (-96 / 73) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-192 / 149) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (32 / 7) true)))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-192 / 145) false))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-49 / 192) true))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (192 / 41) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 96) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-48 / 37) false))))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLRLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-49 / 192) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-64 / 49) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-25 / 96) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (-96 / 73) false)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (25000000 / 5300587) true)))))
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
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (32 / 7) true))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (32 / 7) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-49 / 192) true))))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 7) true)))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-96 / 73) false))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 145) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-96 / 73) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-64 / 49) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-96 / 73) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 43) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (-96 / 73) false))
                          (Tree.witness (32 / 7) true)))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (32 / 7) true))
                    (Tree.witness (-192 / 145) false)))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-25 / 96) true))
                  (Tree.witness (-48 / 37) false)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (32 / 7) true)
                            (Tree.witness (-96 / 73) false))))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 73) false)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-192 / 145) false))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-96 / 73) false)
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
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (32 / 7) true))))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-96 / 73) false))))))
            (Tree.witness (-48 / 37) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 145) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-64 / 49) false)))))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-64 / 49) false))))))
            (Tree.witness (-192 / 149) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-48 / 37) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (32 / 7) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-64 / 49) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-192 / 145) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-192 / 145) false))
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (32 / 7) true))))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-48 / 37) false)))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (192 / 41) true))))))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-4 / 3) false))
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (192 / 43) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-96 / 73) false))
          (Tree.witness (192 / 41) true))))
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-96 / 73) false))
                    (Tree.witness (192 / 41) true))))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 43) true)
                        (Tree.witness (-192 / 143) false))
                      (Tree.witness (-96 / 73) false))
                    (Tree.witness (48 / 11) true)))))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-96 / 73) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLL

end CFM.Six.PhaseCover
