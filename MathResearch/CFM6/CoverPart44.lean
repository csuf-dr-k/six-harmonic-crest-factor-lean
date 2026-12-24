module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLLLLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-19 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 49) true)
        (Tree.witness (-83 / 192) true))
      (Tree.witness (-71 / 192) true)))

private theorem cover2RLLLLLRLRLLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover2RLLLLLRLRLLLTree (by decide +kernel)

private def cover2RLLLLLRLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-23 / 64) true)
                        (Tree.witness (5 / 96) false))
                      (Tree.witness (-73 / 192) true))
                    (Tree.witness (-35 / 96) true))))
              (Tree.witness (1 / 24) false))
            (Tree.witness (-19 / 48) true))
          (Tree.witness (-35 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-8 / 5) false)
                      (Tree.witness (-17 / 48) true))
                    (Tree.witness (-11 / 32) true))
                  (Tree.witness (-192 / 121) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 64) true)
                      (Tree.witness (-73 / 192) true))
                    (Tree.witness (-17 / 48) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 64) true)
                    (Tree.witness (5 / 192) false))
                  (Tree.witness (-163 / 192) true))))
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-157 / 192) true)
                      (Tree.witness (-79 / 192) true))
                    (Tree.witness (-23 / 64) true))))))
          (Tree.split
            (Tree.witness (3 / 64) false)
            (Tree.witness (-37 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 192) false)
            (Tree.witness (-13 / 32) true))
          (Tree.witness (-35 / 96) true)))
      (Tree.split
        (Tree.witness (1 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-163 / 192) true)
                      (Tree.witness (-77 / 192) true))
                    (Tree.witness (1 / 64) false))
                  (Tree.witness (-53 / 64) true)))
              (Tree.witness (1 / 64) false)))
          (Tree.witness (1 / 96) false)))))

private theorem cover2RLLLLLRLRLLRLLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 cover2RLLLLLRLRLLRLLLTree (by decide +kernel)

private def cover2RLLLLLRLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-41 / 96) true)
    (Tree.split
      (Tree.witness (-85 / 192) true)
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-27 / 32) true)
                      (Tree.witness (-29 / 64) true))
                    (Tree.witness (-77 / 192) true)))))
            (Tree.witness (-89 / 192) true))
          (Tree.witness (-13 / 32) true)))))

private theorem cover2RLLLLLRLRLLRLLR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2RLLLLLRLRLLRLLRTree (by decide +kernel)


private theorem cover2RLLLLLRLRLLRLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RLLLLLRLRLLRLLL) (hr.symm ▸ cover2RLLLLLRLRLLRLLR)

private def cover2RLLLLLRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 192) false)
    (Tree.witness (-5 / 12) true))

private theorem cover2RLLLLLRLRLLRLR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 cover2RLLLLLRLRLLRLRTree (by decide +kernel)


private theorem cover2RLLLLLRLRLLRL : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLLRLRLLRLL) (hr.symm ▸ cover2RLLLLLRLRLLRLR)

private def cover2RLLLLLRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-8 / 5) false)
            (Tree.witness (-5 / 12) true))
          (Tree.witness (-71 / 192) true))
        (Tree.witness (-8 / 5) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-8 / 5) false)
            (Tree.split
              (Tree.witness (-8 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (-192 / 121) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-155 / 192) true)
                    (Tree.witness (-192 / 115) false))
                  (Tree.witness (-163 / 192) true)))))
          (Tree.split
            (Tree.witness (-96 / 59) false)
            (Tree.split
              (Tree.witness (-96 / 59) false)
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.witness (-32 / 19) false)))))
        (Tree.witness (-192 / 121) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 25) true)
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.witness (-163 / 192) true)))
              (Tree.witness (1 / 32) false))
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.split
                  (Tree.witness (1 / 32) false)
                  (Tree.witness (-53 / 64) true)))))
          (Tree.witness (7 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 6) true)
            (Tree.split
              (Tree.witness (-96 / 59) false)
              (Tree.split
                (Tree.witness (-48 / 13) true)
                (Tree.witness (-55 / 64) true))))
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (-64 / 39) false))
              (Tree.split
                (Tree.witness (-96 / 25) true)
                (Tree.witness (-163 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-27 / 32) true)
                      (Tree.witness (-27 / 64) true))
                    (Tree.witness (7 / 192) false))
                  (Tree.witness (-27 / 32) true))
                (Tree.witness (-55 / 64) true))
              (Tree.witness (-41 / 48) true)))
          (Tree.witness (5 / 192) false))
        (Tree.witness (-83 / 96) true))))

private theorem cover2RLLLLLRLRLLRRLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 cover2RLLLLLRLRLLRRLLTree (by decide +kernel)

private def cover2RLLLLLRLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-83 / 192) true)
    (Tree.split
      (Tree.witness (-13 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 119) false)
          (Tree.witness (-91 / 192) true))
        (Tree.split
          (Tree.witness (-64 / 39) false)
          (Tree.witness (-29 / 64) true)))))

private theorem cover2RLLLLLRLRLLRRLRL : Exterior true false true (⟨(0), (1 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover2RLLLLLRLRLLRRLRLTree (by decide +kernel)

private def cover2RLLLLLRLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.witness (-79 / 96) true))))
          (Tree.witness (-97 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 96) true)
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.witness (-96 / 23) true))))
          (Tree.witness (-91 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.split
                    (Tree.witness (-55 / 64) true)
                    (Tree.witness (-43 / 96) true)))))
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 6) true)
                  (Tree.split
                    (Tree.witness (-7 / 8) true)
                    (Tree.witness (-7 / 16) true)))
                (Tree.witness (-55 / 64) true))))
          (Tree.witness (-91 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.witness (1 / 48) false))
          (Tree.witness (-29 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.witness (-161 / 192) true))
              (Tree.witness (-41 / 48) true))
            (Tree.witness (-163 / 192) true))
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.witness (-163 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.witness (-64 / 39) false))
              (Tree.witness (-192 / 113) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (-77 / 192) true))
                (Tree.witness (-169 / 192) true))
              (Tree.witness (-43 / 48) true)))
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.split
                  (Tree.witness (-27 / 32) true)
                  (Tree.witness (-5 / 12) true)))))))))

private theorem cover2RLLLLLRLRLLRRLRR : Exterior true false true (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover2RLLLLLRLRLLRRLRRTree (by decide +kernel)


private theorem cover2RLLLLLRLRLLRRLR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLLRLRLLRRLRL) (hr.symm ▸ cover2RLLLLLRLRLLRRLRR)


private theorem cover2RLLLLLRLRLLRRL : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RLLLLLRLRLLRRLL) (hr.symm ▸ cover2RLLLLLRLRLLRRLR)

private def cover2RLLLLLRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.witness (-12 / 7) false)))
      (Tree.witness (1 / 48) false))
    (Tree.split
      (Tree.witness (-25 / 64) true)
      (Tree.split
        (Tree.witness (-27 / 64) true)
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.witness (-96 / 55) false))
                (Tree.witness (0) false))
              (Tree.witness (-83 / 192) true))
            (Tree.witness (-77 / 192) true))))))

private theorem cover2RLLLLLRLRLLRRR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 cover2RLLLLLRLRLLRRRTree (by decide +kernel)


private theorem cover2RLLLLLRLRLLRR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLLRLRLLRRL) (hr.symm ▸ cover2RLLLLLRLRLLRRR)


private theorem cover2RLLLLLRLRLLR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLLRLRLLRL) (hr.symm ▸ cover2RLLLLLRLRLLRR)


private theorem cover2RLLLLLRLRLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLLRLRLLL) (hr.symm ▸ cover2RLLLLLRLRLLR)

private def cover2RLLLLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 192) false)
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.witness (24) false)))
      (Tree.witness (-67 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 49) true)
          (Tree.witness (-96 / 25) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (-192 / 49) true)))
          (Tree.witness (24) false)))
      (Tree.split
        (Tree.witness (1 / 48) false)
        (Tree.split
          (Tree.witness (-79 / 192) true)
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.witness (1 / 192) false))))))

private theorem cover2RLLLLLRLRLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover2RLLLLLRLRLRLTree (by decide +kernel)

private def cover2RLLLLLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 192) false)
                (Tree.witness (-83 / 192) true))
              (Tree.witness (0) false))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 64) false)
                (Tree.witness (-41 / 96) true))
              (Tree.witness (1 / 192) false))))
        (Tree.witness (1 / 64) false)))
    (Tree.witness (-1 / 96) false))

private theorem cover2RLLLLLRLRLRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover2RLLLLLRLRLRRLTree (by decide +kernel)

private def cover2RLLLLLRLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 192) false)
        (Tree.split
          (Tree.witness (-163 / 192) true)
          (Tree.witness (1 / 64) false)))
      (Tree.witness (-169 / 192) true))
    (Tree.witness (1 / 96) false))

private theorem cover2RLLLLLRLRLRRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 cover2RLLLLLRLRLRRRLLTree (by decide +kernel)

private def cover2RLLLLLRLRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.witness (1 / 64) false)))
          (Tree.witness (-91 / 192) true))
        (Tree.split
          (Tree.witness (1 / 96) false)
          (Tree.witness (-11 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 17) true)
              (Tree.witness (-157 / 192) true))
            (Tree.split
              (Tree.witness (-64 / 17) true)
              (Tree.witness (-55 / 64) true)))
          (Tree.witness (-29 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-4) true)
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.witness (-41 / 48) true)))
            (Tree.witness (1 / 64) false))
          (Tree.witness (-83 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.witness (-163 / 192) true))
              (Tree.witness (-167 / 192) true))
            (Tree.witness (-41 / 48) true))
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-83 / 96) true)
                    (Tree.witness (-49 / 96) true))
                  (Tree.witness (0) false))
                (Tree.witness (-41 / 48) true)))))
        (Tree.split
          (Tree.witness (0) false)
          (Tree.split
            (Tree.witness (-7 / 16) true)
            (Tree.witness (-1 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.witness (-41 / 48) true))
            (Tree.witness (-13 / 16) true)))
        (Tree.split
          (Tree.witness (-85 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-163 / 192) true)
                  (Tree.witness (1 / 192) false))
                (Tree.witness (-57 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.witness (-167 / 192) true))
              (Tree.witness (-43 / 48) true)))))))

private theorem cover2RLLLLLRLRLRRRLRL : Exterior true false true (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover2RLLLLLRLRLRRRLRLTree (by decide +kernel)

private def cover2RLLLLLRLRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 7) false)
        (Tree.witness (-1 / 192) false))
      (Tree.witness (192 / 13) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-169 / 192) true)
          (Tree.witness (64 / 3) false))
        (Tree.witness (-1 / 48) false))
      (Tree.split
        (Tree.witness (-55 / 64) true)
        (Tree.witness (-1 / 192) false))))

private theorem cover2RLLLLLRLRLRRRLRR : Exterior true false true (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover2RLLLLLRLRLRRRLRRTree (by decide +kernel)


private theorem cover2RLLLLLRLRLRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLLRLRLRRRLRL) (hr.symm ▸ cover2RLLLLLRLRLRRRLRR)


private theorem cover2RLLLLLRLRLRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RLLLLLRLRLRRRLL) (hr.symm ▸ cover2RLLLLLRLRLRRRLR)

private def cover2RLLLLLRLRLRRRRTree : Tree :=
  (Tree.witness (1 / 48) false)

private theorem cover2RLLLLLRLRLRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 cover2RLLLLLRLRLRRRRTree (by decide +kernel)


private theorem cover2RLLLLLRLRLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLLRLRLRRRL) (hr.symm ▸ cover2RLLLLLRLRLRRRR)


private theorem cover2RLLLLLRLRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLLRLRLRRL) (hr.symm ▸ cover2RLLLLLRLRLRRR)


private theorem cover2RLLLLLRLRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLLRLRLRL) (hr.symm ▸ cover2RLLLLLRLRLRR)


private theorem cover2RLLLLLRLRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLLRLRLL) (hr.symm ▸ cover2RLLLLLRLRLR)

private def cover2RLLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 24) true)
    (Tree.split
      (Tree.witness (-83 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.witness (-7 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 13) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-89 / 192) true)
                        (Tree.witness (-1 / 64) false))
                      (Tree.witness (-97 / 192) true)))
                  (Tree.witness (96 / 7) false))))
            (Tree.witness (-35 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 48) false)
                      (Tree.witness (-95 / 192) true))
                    (Tree.witness (-5 / 12) true)))))
            (Tree.witness (-25 / 48) true))))))

private theorem cover2RLLLLLRLRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover2RLLLLLRLRRTree (by decide +kernel)


private theorem cover2RLLLLLRLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLLLLLRLRL) (hr.symm ▸ cover2RLLLLLRLRR)

public theorem cover2RLLLLLRLR_checked : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := cover2RLLLLLRLR
private def cover5LLRRRRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-192 / 169) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (32 / 5) true)
                    (Tree.witness (-192 / 79) true)))
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.split
                    (Tree.witness (32 / 5) true)
                    (Tree.witness (-15 / 32) true))))))
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.witness (-64 / 55) false)))
        (Tree.split
          (Tree.witness (192 / 31) true)
          (Tree.witness (-91 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.split
              (Tree.witness (-97 / 192) true)
              (Tree.witness (-29 / 64) true)))
          (Tree.witness (-101 / 192) true))
        (Tree.witness (-47 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-25 / 64) true)
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.witness (-89 / 192) true)))
      (Tree.witness (-29 / 64) true)))

private theorem cover5LLRRRRRRLLLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-32 / 13) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 83) false)
          (Tree.witness (192 / 35) true))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRLLLLLRLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 41) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (192 / 35) true)))
              (Tree.witness (-192 / 161) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 79) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-32 / 13) true))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 32) true)
                (Tree.split
                  (Tree.witness (-192 / 157) false)
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 35) true)
                        (Tree.witness (-192 / 77) true))
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (-96 / 79) false))))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 155) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-192 / 157) false)))))
                (Tree.witness (-96 / 77) false))
              (Tree.witness (-50000000 / 18699419) true))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRLLLLLRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRLLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRLLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.witness (-9 / 16) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 155) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 157) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (64 / 13) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-64 / 51) false))))))
    (Tree.split
      (Tree.witness (-107 / 192) true)
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRLLLLLRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRLLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLLLLRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRLLLLLRLRR)


private theorem cover5LLRRRRRRLLLLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRLLLLLRLR)

private def cover5LLRRRRRRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (64 / 35) false)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-64 / 23) true))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (192 / 107) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (24 / 13) false))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (192 / 107) false)))))

private theorem cover5LLRRRRRRLLLLLRRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 192) true)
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 19) true)
                      (Tree.witness (-59 / 192) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (24 / 5) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-50000000 / 18699419) true)))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-71 / 192) true))))
    (Tree.split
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
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.witness (-89 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-7 / 16) true))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.witness (192 / 113) false)
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.witness (192 / 41) true)))))))

private theorem cover5LLRRRRRRLLLLLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLLLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRLLLLLRRR)


private theorem cover5LLRRRRRRLLLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRLLLLLRR)


private theorem cover5LLRRRRRRLLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRLLLLLR)

private def cover5LLRRRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-97 / 192) true)
      (Tree.witness (-23 / 48) true))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (64 / 37) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-97 / 192) true))))
            (Tree.witness (-33 / 64) true))))))

private theorem cover5LLRRRRRRLLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRLLLLR)

private def cover5LLRRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 29) true)
          (Tree.witness (-103 / 192) true))
        (Tree.witness (64 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (6) true))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (192 / 31) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (96 / 17) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.witness (-25 / 48) true)
      (Tree.split
        (Tree.witness (-29 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-9 / 16) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (16 / 9) false)))
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (32 / 19) false)
                    (Tree.witness (-9 / 16) true))))
              (Tree.witness (-113 / 192) true))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRLLLR)

public theorem cover5LLRRRRRRLLL_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLLTree : Tree :=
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true)))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (15679283 / 100000000) false))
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))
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
              (Tree.witness (-1638027 / 6250000) true))))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRRR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (1185 / 2048), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (1185 / 2048), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (1051 / 2048), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (1051 / 2048), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRRTree : Tree :=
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
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false)))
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
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 32) false)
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
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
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
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRR_checked : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (192 / 41) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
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
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-9 / 32) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-55 / 192) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-9 / 32) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-5 / 8) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-119 / 192) true)))
              (Tree.witness (32 / 7) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true))))))
        (Tree.witness (192 / 41) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 8) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.witness (32 / 7) true))))
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true))))
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (32 / 7) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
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
                              (Tree.witness (29 / 192) false))
                            (Tree.witness (-64 / 49) false))
                          (Tree.witness (32 / 7) true))
                        (Tree.split
                          (Tree.witness (29 / 192) false)
                          (Tree.split
                            (Tree.witness (29 / 192) false)
                            (Tree.witness (-5 / 8) true)))))))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.witness (32 / 7) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (29 / 192) false)))
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-5 / 8) true))))))
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (32 / 7) true)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-119 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (32 / 7) true))))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-119 / 192) true))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (79 / 128), (159 / 256), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (79 / 128), (159 / 256), (37 / 128), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-64 / 49) false))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-64 / 49) false))
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-119 / 192) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-119 / 192) true)))))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-64 / 49) false)))))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRLL : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-87 / 512), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-17 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-17 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true)))
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (-5 / 8) true)))
            (Tree.witness (-119 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-5 / 8) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRLR : Exterior false true false (⟨(-87 / 512), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-87 / 512), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) 0 = (⟨(-11 / 64), (-87 / 512), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) 0 = (⟨(-87 / 512), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (32 / 7) true))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (75 / 256), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (75 / 256), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (75 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (75 / 256), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (79 / 128), (159 / 256), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (159 / 256), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLRTree : Tree :=
  (Tree.witness (32 / 7) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-13 / 48) true))))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true)))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (7 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-13 / 48) true))
                (Tree.witness (29 / 192) false)))
            (Tree.witness (32 / 7) true))
          (Tree.witness (29 / 192) false))
        (Tree.witness (-17 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-119 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (32 / 7) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-5 / 8) true)))
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-119 / 192) true))))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-5 / 8) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-119 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true)))))
          (Tree.witness (-119 / 192) true))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-119 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-64 / 49) false))
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-64 / 49) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-13 / 48) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-5 / 8) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-5 / 8) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-64 / 49) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-64 / 49) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-13 / 48) true)))
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-5 / 8) true)))))))))
      (Tree.witness (-64 / 49) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true)))))
      (Tree.witness (-5 / 8) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 41) true)))
    (Tree.witness (-5 / 8) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-5 / 8) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true))
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (32 / 7) true))))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (32 / 7) true))
                      (Tree.witness (7 / 48) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-119 / 192) true))
                        (Tree.witness (-119 / 192) true))
                      (Tree.witness (-5 / 8) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-121 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-119 / 192) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (32 / 7) true)))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-119 / 192) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-64 / 49) false))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (-5 / 8) true)
                        (Tree.witness (-53 / 192) true)))
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-119 / 192) true)))
              (Tree.witness (-13 / 48) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-5 / 8) true)))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true)))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true)))
              (Tree.witness (-53 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-119 / 192) true))))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (79 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (79 / 128), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLRTree : Tree :=
  (Tree.witness (32 / 7) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-53 / 192) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRLRTree : Tree :=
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
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-9 / 32) true))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-9 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-5 / 8) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-13 / 48) true)))
            (Tree.witness (-119 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-5 / 8) true)))
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-119 / 192) true)
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRL_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRL

end CFM.Six.PhaseCover
