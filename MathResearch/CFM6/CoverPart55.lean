module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLLLLLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 96) true)
            (Tree.split
              (Tree.witness (-64 / 39) false)
              (Tree.witness (-55 / 64) true)))
          (Tree.split
            (Tree.witness (-83 / 96) true)
            (Tree.split
              (Tree.witness (-48 / 29) false)
              (Tree.witness (-163 / 192) true))))
        (Tree.witness (-83 / 96) true))
      (Tree.witness (-85 / 96) true))
    (Tree.witness (-57 / 64) true))

private theorem cover2RRLLLLLLRLLLRLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 cover2RRLLLLLLRLLLRLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 29) false)
              (Tree.witness (-85 / 192) true))
            (Tree.witness (-25 / 64) true))
          (Tree.witness (-96 / 59) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.witness (64 / 49) false))
            (Tree.split
              (Tree.witness (-32 / 19) false)
              (Tree.split
                (Tree.witness (-192 / 113) false)
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (32 / 25) false)))))
          (Tree.witness (-192 / 115) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.witness (-85 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (-55 / 64) true))
                (Tree.witness (-55 / 64) true))
              (Tree.witness (-83 / 192) true)))
          (Tree.split
            (Tree.witness (-157 / 192) true)
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.witness (-163 / 192) true)))))
        (Tree.witness (-5 / 6) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 24) true)
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.split
              (Tree.witness (-12 / 7) false)
              (Tree.witness (-89 / 192) true)))))
      (Tree.split
        (Tree.witness (-89 / 192) true)
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 64) true)
              (Tree.witness (-1 / 2) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-55 / 64) true))
                (Tree.witness (-55 / 64) true))
              (Tree.witness (-91 / 192) true)))))))

private theorem cover2RRLLLLLLRLLLRLRLLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLLRLRLLLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 113) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.split
                (Tree.witness (-32 / 19) false)
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.witness (-27 / 32) true)))))
            (Tree.witness (-64 / 37) false))
          (Tree.witness (-192 / 115) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.witness (-41 / 48) true))
              (Tree.witness (-41 / 96) true))
            (Tree.witness (-77 / 192) true))
          (Tree.witness (-192 / 113) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.witness (-7 / 8) true))
                (Tree.witness (-7 / 8) true)))
            (Tree.split
              (Tree.witness (-85 / 96) true)
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.witness (-29 / 32) true)))))
          (Tree.witness (-167 / 192) true))))
    (Tree.split
      (Tree.witness (-79 / 192) true)
      (Tree.split
        (Tree.witness (-43 / 96) true)
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (-27 / 32) true))
                (Tree.witness (-41 / 48) true))
              (Tree.witness (-29 / 64) true))
            (Tree.witness (-13 / 32) true))))))

private theorem cover2RRLLLLLLRLLLRLRLLLR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLLRLRLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLRLRLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRLLLRLRLLLL) (hr.symm ▸ cover2RRLLLLLLRLLLRLRLLLR)

private def cover2RRLLLLLLRLLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 115) false)
      (Tree.split
        (Tree.witness (-64 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.witness (-192 / 115) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 16) true)
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.witness (-89 / 192) true)))
            (Tree.witness (-41 / 48) true)))))
    (Tree.split
      (Tree.witness (-192 / 115) false)
      (Tree.split
        (Tree.witness (-32 / 19) false)
        (Tree.split
          (Tree.witness (-64 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.witness (-85 / 192) true))
              (Tree.witness (-96 / 55) false))
            (Tree.witness (-32 / 19) false))))))

private theorem cover2RRLLLLLLRLLLRLRLLR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLRLLLRLRLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLRLRLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRLLLRLRLLL) (hr.symm ▸ cover2RRLLLLLLRLLLRLRLLR)

private def cover2RRLLLLLLRLLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.witness (96 / 73) false)))
            (Tree.witness (-55 / 64) true))
          (Tree.witness (-167 / 192) true))
        (Tree.witness (-169 / 192) true))
      (Tree.split
        (Tree.witness (64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 37) false)
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.witness (48 / 37) false))))
          (Tree.witness (192 / 151) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.split
                  (Tree.witness (48 / 37) false)
                  (Tree.witness (-167 / 192) true)))
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.split
                  (Tree.witness (-64 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-3 / 8) true)
                      (Tree.witness (-85 / 96) true))
                    (Tree.witness (-43 / 48) true)))))
            (Tree.witness (-192 / 113) false))
          (Tree.witness (-85 / 96) true))
        (Tree.witness (-43 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 19) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 109) false)
                (Tree.witness (96 / 73) false))
              (Tree.split
                (Tree.witness (-64 / 37) false)
                (Tree.witness (24 / 19) false))))
          (Tree.witness (96 / 77) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 149) false)
                  (Tree.witness (-85 / 96) true))
                (Tree.witness (64 / 49) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.witness (96 / 77) false))
                  (Tree.witness (-85 / 96) true))
                (Tree.witness (-79 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.witness (-41 / 48) true)))
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-83 / 192) true)
                    (Tree.witness (64 / 51) false))
                  (Tree.split
                    (Tree.witness (-41 / 96) true)
                    (Tree.witness (-43 / 48) true))))))
          (Tree.split
            (Tree.witness (192 / 157) false)
            (Tree.witness (-85 / 96) true))))))

private theorem cover2RRLLLLLLRLLLRLRLRL : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLRLLLRLRLRLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-169 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.witness (4 / 3) false))
              (Tree.witness (-96 / 55) false))
            (Tree.witness (-163 / 192) true))
          (Tree.witness (-163 / 192) true))
        (Tree.witness (-55 / 64) true)))
    (Tree.split
      (Tree.witness (-43 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-12 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-173 / 192) true)
                (Tree.witness (192 / 149) false))
              (Tree.witness (-96 / 55) false))
            (Tree.witness (-43 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.split
                (Tree.witness (-11 / 12) true)
                (Tree.split
                  (Tree.witness (-96 / 55) false)
                  (Tree.witness (-173 / 192) true))))
            (Tree.witness (-173 / 192) true))
          (Tree.witness (-175 / 192) true)))))

private theorem cover2RRLLLLLLRLLLRLRLRR : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLRLLLRLRLRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLRLRLR : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRLLLRLRLRL) (hr.symm ▸ cover2RRLLLLLLRLLLRLRLRR)


private theorem cover2RRLLLLLLRLLLRLRL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRLLLRLRLL) (hr.symm ▸ cover2RRLLLLLLRLLLRLRLR)

private def cover2RRLLLLLLRLLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-161 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-163 / 192) true)
                (Tree.witness (-95 / 192) true))
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.witness (-89 / 192) true)))
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.witness (-89 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 16) true)
            (Tree.split
              (Tree.witness (-53 / 64) true)
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.witness (-95 / 192) true))))
          (Tree.witness (-163 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.witness (-79 / 192) true))
              (Tree.witness (1 / 64) false))
            (Tree.witness (-167 / 192) true))
          (Tree.witness (-43 / 48) true))
        (Tree.witness (-43 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (-85 / 96) true))
                (Tree.witness (-29 / 64) true))
              (Tree.witness (-77 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.witness (-85 / 192) true))
              (Tree.split
                (Tree.witness (-57 / 64) true)
                (Tree.witness (-85 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.witness (-15 / 32) true))
              (Tree.witness (-5 / 12) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 32) true)
                (Tree.witness (-83 / 192) true))
              (Tree.split
                (Tree.witness (-11 / 12) true)
                (Tree.witness (-83 / 192) true)))
            (Tree.witness (-57 / 64) true))))))

private theorem cover2RRLLLLLLRLLLRLRRLL : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLRLLLRLRRLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-85 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-157 / 192) true)
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.witness (-49 / 96) true)))
            (Tree.witness (-41 / 48) true))
          (Tree.witness (-83 / 96) true))
        (Tree.witness (-83 / 96) true)))
    (Tree.split
      (Tree.witness (-173 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.witness (-23 / 48) true))
              (Tree.witness (-41 / 96) true))
            (Tree.witness (-64 / 37) false))
          (Tree.witness (-83 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.split
                (Tree.witness (-175 / 192) true)
                (Tree.witness (-29 / 64) true)))
            (Tree.witness (-173 / 192) true))
          (Tree.witness (-11 / 12) true)))))

private theorem cover2RRLLLLLLRLLLRLRRLR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLRLLLRLRRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLRLRRL : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRLLLRLRRLL) (hr.symm ▸ cover2RRLLLLLLRLLLRLRRLR)

private def cover2RRLLLLLLRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-163 / 192) true)
      (Tree.split
        (Tree.witness (-179 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.split
                    (Tree.witness (32 / 25) false)
                    (Tree.witness (-57 / 64) true)))
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-83 / 192) true)
                      (Tree.witness (-43 / 48) true))
                    (Tree.witness (-173 / 192) true))))
              (Tree.witness (-43 / 48) true))
            (Tree.witness (-175 / 192) true))
          (Tree.witness (-11 / 12) true))))
    (Tree.witness (-43 / 48) true))

private theorem cover2RRLLLLLLRLLLRLRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 cover2RRLLLLLLRLLLRLRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLRLRR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRLLLRLRRL) (hr.symm ▸ cover2RRLLLLLLRLLLRLRRR)


private theorem cover2RRLLLLLLRLLLRLR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRLLLRLRL) (hr.symm ▸ cover2RRLLLLLLRLLLRLRR)


private theorem cover2RRLLLLLLRLLLRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRLLLRLL) (hr.symm ▸ cover2RRLLLLLLRLLLRLR)

private def cover2RRLLLLLLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 32) false)
            (Tree.split
              (Tree.witness (-12 / 7) false)
              (Tree.witness (1 / 64) false)))
          (Tree.witness (0) false))
        (Tree.witness (-64 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 48) true)
          (Tree.witness (1 / 64) false))
        (Tree.witness (-59 / 64) true)))
    (Tree.split
      (Tree.witness (1 / 64) false)
      (Tree.witness (-31 / 32) true)))

private theorem cover2RRLLLLLLRLLLRRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 0 cover2RRLLLLLLRLLLRRLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 109) false)
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.witness (-192 / 109) false))))
        (Tree.witness (-27 / 64) true))
      (Tree.witness (-77 / 192) true))
    (Tree.witness (-96 / 53) false))

private theorem cover2RRLLLLLLRLLLRRRLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 2 cover2RRLLLLLLRLLLRRRLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 55) false)
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (-85 / 96) true))))
            (Tree.witness (-71 / 192) true))
          (Tree.witness (-64 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 96) true)
              (Tree.split
                (Tree.witness (16 / 13) false)
                (Tree.witness (-59 / 64) true)))
            (Tree.split
              (Tree.witness (-89 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (48 / 41) false))
                (Tree.witness (-59 / 64) true))))
          (Tree.witness (-175 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-173 / 192) true)
            (Tree.witness (1 / 192) false))
          (Tree.witness (-89 / 96) true))
        (Tree.witness (-181 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.witness (-192 / 107) false))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 51) false)
            (Tree.witness (-71 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 9) false)
              (Tree.witness (64 / 51) false))
            (Tree.split
              (Tree.witness (-192 / 107) false)
              (Tree.witness (-3 / 8) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 9) false)
                (Tree.witness (-59 / 64) true))
              (Tree.witness (-13 / 32) true))
            (Tree.witness (-25 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 12) true)
              (Tree.witness (96 / 77) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (-181 / 192) true))
                (Tree.witness (-91 / 96) true))
              (Tree.witness (-25 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 16) true)
              (Tree.split
                (Tree.witness (96 / 79) false)
                (Tree.witness (-89 / 96) true)))
            (Tree.split
              (Tree.witness (-181 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.witness (-11 / 12) true))
                (Tree.witness (-179 / 192) true))))))))

private theorem cover2RRLLLLLLRLLLRRRLRLL : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLLRRRLRLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-73 / 192) true)
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.witness (-64 / 35) false)))
      (Tree.witness (0) false))
    (Tree.split
      (Tree.witness (-37 / 96) true)
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-179 / 192) true)
              (Tree.witness (-13 / 32) true))
            (Tree.witness (-77 / 192) true))))))

private theorem cover2RRLLLLLLRLLLRRRLRLR : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 8), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 8), (0), (-3 / 4), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLLRRRLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLRRRLRL : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (-1 / 8), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 8), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRLLLRRRLRLL) (hr.symm ▸ cover2RRLLLLLLRLLLRRRLRLR)

private def cover2RRLLLLLLRLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 109) false)
      (Tree.split
        (Tree.witness (-192 / 109) false)
        (Tree.split
          (Tree.witness (-192 / 107) false)
          (Tree.witness (-89 / 96) true))))
    (Tree.witness (-32 / 17) false))

private theorem cover2RRLLLLLLRLLLRRRLRR : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLRLLLRRRLRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLRRRLR : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-5 / 8), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRLLLRRRLRL) (hr.symm ▸ cover2RRLLLLLLRLLLRRRLRR)


private theorem cover2RRLLLLLLRLLLRRRL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (0), (1 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRLLLRRRLL) (hr.symm ▸ cover2RRLLLLLLRLLLRRRLR)

private def cover2RRLLLLLLRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 192) false)
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.witness (0) false)))
        (Tree.witness (-35 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 109) false)
            (Tree.witness (-15 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.witness (-96 / 55) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 64) true)
                    (Tree.witness (-41 / 96) true))
                  (Tree.witness (-77 / 192) true))
                (Tree.witness (-43 / 48) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.witness (-25 / 64) true)))
              (Tree.witness (-89 / 96) true))))
        (Tree.witness (-1 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-91 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 64) true)
                    (Tree.witness (-13 / 32) true))
                  (Tree.witness (-25 / 64) true))
                (Tree.split
                  (Tree.witness (-57 / 64) true)
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.witness (-79 / 192) true))))
              (Tree.witness (-179 / 192) true))
            (Tree.witness (-179 / 192) true)))
        (Tree.witness (-1 / 96) false))
      (Tree.split
        (Tree.witness (-179 / 192) true)
        (Tree.split
          (Tree.witness (-47 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 96) false)
                (Tree.witness (-91 / 96) true))
              (Tree.witness (-47 / 48) true))
            (Tree.witness (-47 / 48) true))))))

private theorem cover2RRLLLLLLRLLLRRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover2RRLLLLLLRLLLRRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLRRR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRLLLRRRL) (hr.symm ▸ cover2RRLLLLLLRLLLRRRR)


private theorem cover2RRLLLLLLRLLLRR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRLLLRRL) (hr.symm ▸ cover2RRLLLLLLRLLLRRR)


private theorem cover2RRLLLLLLRLLLR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRLLLRL) (hr.symm ▸ cover2RRLLLLLLRLLLRR)

public theorem cover2RRLLLLLLRLLLR_checked : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := cover2RRLLLLLLRLLLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLLTree : Tree :=
  (Tree.split
    Tree.localLeaf
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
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
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false)))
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
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          Tree.localLeaf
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
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            Tree.localLeaf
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
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (-50000000 / 38852541) false)))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (147 / 256), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            Tree.localLeaf
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-50000000 / 18699419) true))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRL_checked : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLLRRLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRRTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRRTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (5 / 32) false)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLLTree : Tree :=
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
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false))))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-50000000 / 38852541) false))))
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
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
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-1638027 / 6250000) true))))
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
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.witness (-192 / 149) false))
                    (Tree.witness (-50000000 / 38852541) false))))))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 38852541) false)))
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-1638027 / 6250000) true))))))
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
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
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
                  (Tree.witness (-60607241 / 100000000) true))))))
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
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false)))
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
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-60607241 / 100000000) true))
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
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (-192 / 149) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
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
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-39 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRRLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-17 / 64) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRRTree : Tree :=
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-50000000 / 38852541) false)))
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
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLRTree : Tree :=
  (Tree.witness (-17 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 149) false))))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLLRTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (5 / 32) false)))))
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
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-39 / 64) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-1638027 / 6250000) true)))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLRTree : Tree :=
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
            (Tree.witness (5 / 32) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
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
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-50000000 / 38852541) false))))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRL
private def cover7RLRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (5 / 48) false)
      (Tree.split
        (Tree.witness (3 / 32) false)
        (Tree.witness (-149 / 192) true)))
    (Tree.witness (7 / 96) false))

private theorem cover7RLRLRLRRLL : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover7RLRLRLRRLLTree (by decide +kernel)

public theorem cover7RLRLRLRRLL_checked : Exterior false false false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := cover7RLRLRLRRLL
private def cover7RLRLRLRRLRLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-137 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-35 / 48) true)
                        (Tree.witness (-35 / 96) true))
                      (Tree.witness (1 / 12) false))
                    (Tree.witness (-139 / 192) true)))
                (Tree.witness (5 / 64) false))
              (Tree.witness (-3 / 8) true))
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.witness (-23 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.witness (-35 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-71 / 96) true))
                (Tree.witness (-71 / 96) true))
              (Tree.witness (-67 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.split
                        (Tree.witness (-71 / 96) true)
                        (Tree.witness (-23 / 64) true)))
                    (Tree.witness (-47 / 64) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (-47 / 64) true))
                  (Tree.witness (-143 / 192) true))))
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-143 / 192) true)
                        (Tree.witness (-67 / 192) true))
                      (Tree.split
                        (Tree.witness (-143 / 192) true)
                        (Tree.witness (-67 / 192) true)))
                    (Tree.witness (-71 / 96) true)))
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.witness (-3 / 4) true)))))
          (Tree.witness (-137 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.split
            (Tree.witness (-23 / 32) true)
            (Tree.witness (13 / 192) false)))
        (Tree.witness (-143 / 192) true))))

private theorem cover7RLRLRLRRLRLRRLLLLLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 cover7RLRLRLRRLRLRRLLLLLLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (13 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.witness (-11 / 32) true))
            (Tree.witness (7 / 96) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.split
                    (Tree.witness (5 / 64) false)
                    (Tree.split
                      (Tree.witness (-47 / 64) true)
                      (Tree.witness (7 / 96) false))))
                (Tree.witness (13 / 192) false)))
            (Tree.witness (13 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (-71 / 96) true))
                  (Tree.witness (-145 / 192) true))
                (Tree.witness (-145 / 192) true)))
            (Tree.witness (7 / 96) false))))
      (Tree.witness (11 / 192) false)))

private theorem cover7RLRLRLRRLRLRRLLLLLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 cover7RLRLRLRRLRLRRLLLLLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRLLLLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7RLRLRLRRLRLRRLLLLLL) (hr.symm ▸ cover7RLRLRLRRLRLRRLLLLLR)

private def cover7RLRLRLRRLRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-49 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (-35 / 48) true))))
            (Tree.witness (-47 / 64) true))
          (Tree.witness (-3 / 4) true))
        (Tree.witness (-3 / 4) true)))
    (Tree.split
      (Tree.witness (-37 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (1 / 12) false)))
              (Tree.witness (1 / 12) false))
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (-145 / 192) true)))))
          (Tree.witness (-145 / 192) true))
        (Tree.witness (-145 / 192) true))))

private theorem cover7RLRLRLRRLRLRRLLLLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover7RLRLRLRRLRLRRLLLLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRLLLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7RLRLRLRRLRLRRLLLLL) (hr.symm ▸ cover7RLRLRLRRLRLRRLLLLR)

private def cover7RLRLRLRRLRLRRLLLRTree : Tree :=
  (Tree.witness (-143 / 192) true)

private theorem cover7RLRLRLRRLRLRRLLLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 cover7RLRLRLRRLRLRRLLLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRLLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7RLRLRLRRLRLRRLLLL) (hr.symm ▸ cover7RLRLRLRRLRLRRLLLR)

private def cover7RLRLRLRRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 16) false)
    (Tree.witness (-155 / 192) true))

private theorem cover7RLRLRLRRLRLRRLLR : Exterior false false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover7RLRLRLRRLRLRRLLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRLL : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7RLRLRLRRLRLRRLLL) (hr.symm ▸ cover7RLRLRLRRLRLRRLLR)

private def cover7RLRLRLRRLRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.witness (-23 / 64) true)
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.witness (-37 / 96) true)
                    (Tree.witness (-71 / 96) true)))
                (Tree.witness (-13 / 32) true)))))
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-23 / 32) true))
                (Tree.witness (-13 / 32) true))
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.witness (-37 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.witness (-27 / 64) true))
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (-25 / 64) true))))))
      (Tree.witness (-27 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.witness (-71 / 192) true)
                    (Tree.witness (-47 / 64) true)))
                (Tree.witness (-25 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (13 / 192) false))
                (Tree.witness (-73 / 192) true)))))
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.witness (5 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.witness (-35 / 96) true))
              (Tree.witness (1 / 16) false)))))
      (Tree.witness (-25 / 64) true)))

private theorem cover7RLRLRLRRLRLRRLRLLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 cover7RLRLRLRRLRLRRLRLLLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.witness (-43 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 96) true)
                    (Tree.witness (-143 / 192) true))
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (-79 / 192) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-5 / 12) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.witness (-43 / 96) true))))
          (Tree.witness (-35 / 48) true)))
      (Tree.witness (-29 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 192) true)
                    (Tree.witness (-143 / 192) true))
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (-25 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-35 / 96) true)
                    (Tree.witness (-35 / 48) true))
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (-149 / 192) true)))
                (Tree.witness (-3 / 8) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-73 / 192) true))
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.witness (-35 / 96) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.witness (-79 / 192) true))
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.witness (-25 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (-73 / 96) true)))
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (-73 / 96) true))))
            (Tree.witness (-73 / 96) true))))
      (Tree.witness (-19 / 48) true)))

private theorem cover7RLRLRLRRLRLRRLRLLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 cover7RLRLRLRRLRLRRLRLLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRLRLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover7RLRLRLRRLRLRRLRLLL) (hr.symm ▸ cover7RLRLRLRRLRLRRLRLLR)

private def cover7RLRLRLRRLRLRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 13) true)
                (Tree.witness (-35 / 48) true))
              (Tree.witness (192 / 53) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 53) true)
                    (Tree.split
                      (Tree.witness (96 / 65) false)
                      (Tree.split
                        (Tree.witness (-143 / 192) true)
                        (Tree.witness (-35 / 96) true))))
                  (Tree.witness (64 / 17) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-35 / 48) true)
                      (Tree.split
                        (Tree.witness (-73 / 96) true)
                        (Tree.witness (-17 / 48) true)))
                    (Tree.witness (-3 / 4) true))
                  (Tree.witness (-73 / 96) true)))
              (Tree.witness (3 / 2) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (-139 / 192) true)))
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (192 / 53) true))
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (-145 / 192) true))))))
        (Tree.witness (192 / 53) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (-143 / 192) true)))
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.witness (-3 / 4) true))
                (Tree.witness (-3 / 4) true))))
          (Tree.witness (-3 / 4) true))
        (Tree.witness (-37 / 48) true)))
    (Tree.split
      (Tree.witness (96 / 65) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.split
            (Tree.witness (-41 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.witness (-143 / 192) true))
              (Tree.witness (-7 / 16) true))))
        (Tree.witness (24 / 7) true))))

private theorem cover7RLRLRLRRLRLRRLRLRLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) 4 cover7RLRLRLRRLRLRRLRLRLLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRRLRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (-1 / 3) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-143 / 192) true)
                  (Tree.witness (-23 / 64) true))
                (Tree.split
                  (Tree.witness (-143 / 192) true)
                  (Tree.witness (-23 / 64) true))))
            (Tree.split
              (Tree.witness (48 / 13) true)
              (Tree.witness (-145 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 96) true)
                  (Tree.witness (-67 / 192) true))
                (Tree.witness (13 / 192) false))
              (Tree.witness (-145 / 192) true))
            (Tree.witness (-37 / 48) true)))
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.witness (64 / 43) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (-17 / 48) true))
                (Tree.witness (-21 / 64) true)))
            (Tree.split
              (Tree.witness (96 / 67) false)
              (Tree.witness (-3 / 4) true)))
          (Tree.witness (13 / 192) false))
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.witness (-35 / 96) true)
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.split
                (Tree.witness (192 / 131) false)
                (Tree.witness (5 / 64) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.witness (192 / 133) false))
          (Tree.split
            (Tree.witness (-23 / 64) true)
            (Tree.witness (-73 / 96) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.witness (-67 / 192) true))
                (Tree.witness (1 / 12) false))
              (Tree.witness (-73 / 96) true))
            (Tree.witness (-37 / 48) true))
          (Tree.witness (-149 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 96) true)
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.split
                  (Tree.witness (-37 / 48) true)
                  (Tree.witness (-23 / 64) true)))))
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.witness (-49 / 64) true))))))

private theorem cover7RLRLRLRRLRLRRLRLRLRLLL : Exterior false false false (⟨(0), (1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 cover7RLRLRLRRLRLRRLRLRLRLLLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRRLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 13) true)
      (Tree.split
        (Tree.witness (-37 / 48) true)
        (Tree.witness (32 / 9) true)))
    (Tree.witness (-73 / 96) true))

private theorem cover7RLRLRLRRLRLRRLRLRLRLLR : Exterior false false false (⟨(0), (1 / 16), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 16), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 2 cover7RLRLRLRRLRLRRLRLRLRLLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRLRLRLRLL : Exterior false false false (⟨(0), (1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(0), (1 / 16), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(0), (1 / 16), (-1 / 16), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover7RLRLRLRRLRLRRLRLRLRLLL) (hr.symm ▸ cover7RLRLRLRRLRLRRLRLRLRLLR)

private def cover7RLRLRLRRLRLRRLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.witness (-145 / 192) true))
            (Tree.witness (-3 / 4) true)))
        (Tree.witness (1 / 16) false))
      (Tree.witness (-73 / 96) true))
    (Tree.witness (-151 / 192) true))

private theorem cover7RLRLRLRRLRLRRLRLRLRLR : Exterior false false false (⟨(1 / 16), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(1 / 16), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 1 cover7RLRLRLRRLRLRRLRLRLRLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRLRLRLRL : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(0), (1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(1 / 16), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover7RLRLRLRRLRLRRLRLRLRLL) (hr.symm ▸ cover7RLRLRLRRLRLRRLRLRLRLR)

private def cover7RLRLRLRRLRLRRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-71 / 192) true)
      (Tree.witness (24 / 7) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.witness (96 / 65) false)))
            (Tree.witness (-77 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (11 / 192) false))
            (Tree.witness (-37 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (-71 / 96) true))
            (Tree.witness (-13 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (-37 / 48) true)))
              (Tree.witness (1 / 16) false))
            (Tree.witness (-25 / 64) true))))
      (Tree.split
        (Tree.witness (192 / 131) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-149 / 192) true)
            (Tree.witness (64 / 43) false))
          (Tree.split
            (Tree.witness (-25 / 32) true)
            (Tree.witness (16 / 11) false))))))

private theorem cover7RLRLRLRRLRLRRLRLRLRR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) 0 cover7RLRLRLRRLRLRRLRLRLRRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRLRLRLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 4 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 4 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) 4 (hl.symm ▸ cover7RLRLRLRRLRLRRLRLRLRL) (hr.symm ▸ cover7RLRLRLRRLRLRRLRLRLRR)


private theorem cover7RLRLRLRRLRLRRLRLRL : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-7 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover7RLRLRLRRLRLRRLRLRLL) (hr.symm ▸ cover7RLRLRLRRLRLRRLRLRLR)

private def cover7RLRLRLRRLRLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-35 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 12) true)
          (Tree.split
            (Tree.witness (32 / 9) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-15 / 32) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (-73 / 96) true)))
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (-49 / 64) true))
                  (Tree.witness (-49 / 64) true))))
            (Tree.witness (-49 / 64) true))
          (Tree.witness (-25 / 32) true))
        (Tree.witness (-25 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.witness (-3 / 4) true)))
                (Tree.witness (-13 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (-145 / 192) true))
                (Tree.witness (-7 / 16) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 48) true)
                    (Tree.witness (-145 / 192) true))
                  (Tree.witness (-73 / 96) true))
                (Tree.witness (-79 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (192 / 55) true))
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (192 / 131) false)))
            (Tree.witness (-35 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.witness (-5 / 12) true))
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (-25 / 64) true)))
            (Tree.witness (-71 / 96) true))
          (Tree.witness (-37 / 48) true)))))

private theorem cover7RLRLRLRRLRLRRLRLRR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 cover7RLRLRLRRLRLRRLRLRRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRLRLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover7RLRLRLRRLRLRRLRLRL) (hr.symm ▸ cover7RLRLRLRRLRLRRLRLRR)


private theorem cover7RLRLRLRRLRLRRLRL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover7RLRLRLRRLRLRRLRLL) (hr.symm ▸ cover7RLRLRLRRLRLRRLRLR)

private def cover7RLRLRLRRLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.witness (-143 / 192) true)))
            (Tree.witness (1 / 24) false))
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.witness (1 / 16) false)))
        (Tree.split
          (Tree.witness (3 / 64) false)
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.witness (1 / 24) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.split
            (Tree.witness (-41 / 96) true)
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (11 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.witness (-7 / 16) true))
                  (Tree.witness (11 / 192) false))
                (Tree.split
                  (Tree.witness (-71 / 96) true)
                  (Tree.split
                    (Tree.witness (-149 / 192) true)
                    (Tree.witness (-5 / 12) true)))))
            (Tree.witness (3 / 64) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.witness (-83 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-25 / 64) true)
                        (Tree.witness (-49 / 64) true))
                      (Tree.witness (-73 / 96) true))
                    (Tree.witness (-19 / 48) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-49 / 64) true)
                    (Tree.witness (-79 / 192) true))))
              (Tree.witness (-3 / 4) true))
            (Tree.witness (-47 / 64) true)))
        (Tree.split
          (Tree.witness (-25 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 96) false)
                    (Tree.split
                      (Tree.witness (-25 / 64) true)
                      (Tree.witness (1 / 24) false)))
                  (Tree.witness (3 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 48) true)
                    (Tree.split
                      (Tree.witness (-19 / 48) true)
                      (Tree.witness (-73 / 96) true)))
                  (Tree.witness (5 / 96) false)))
              (Tree.witness (-73 / 96) true))
            (Tree.witness (7 / 192) false))))
      (Tree.witness (-145 / 192) true)))

private theorem cover7RLRLRLRRLRLRRLRR : Exterior false false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 cover7RLRLRLRRLRLRRLRRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRLR : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover7RLRLRLRRLRLRRLRL) (hr.symm ▸ cover7RLRLRLRRLRLRRLRR)


private theorem cover7RLRLRLRRLRLRRL : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover7RLRLRLRRLRLRRLL) (hr.symm ▸ cover7RLRLRLRRLRLRRLR)

private def cover7RLRLRLRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.witness (-155 / 192) true))
              (Tree.witness (-155 / 192) true)))
          (Tree.witness (3 / 64) false))
        (Tree.witness (-77 / 96) true)))
    (Tree.witness (7 / 192) false))

private theorem cover7RLRLRLRRLRLRRRL : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 cover7RLRLRLRRLRLRRRLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.witness (5 / 96) false))
        (Tree.witness (-73 / 192) true))
      (Tree.witness (-21 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-35 / 96) true)
                      (Tree.split
                        (Tree.witness (-11 / 32) true)
                        (Tree.witness (-145 / 192) true)))
                    (Tree.witness (11 / 192) false))
                  (Tree.witness (-71 / 192) true))
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-67 / 192) true)
                      (Tree.witness (-149 / 192) true))
                    (Tree.witness (-149 / 192) true))
                  (Tree.witness (-23 / 64) true))
                (Tree.split
                  (Tree.witness (1 / 16) false)
                  (Tree.witness (-23 / 64) true)))))
          (Tree.witness (1 / 16) false))
        (Tree.witness (-3 / 8) true))
      (Tree.split
        (Tree.witness (11 / 192) false)
        (Tree.witness (-3 / 8) true))))

private theorem cover7RLRLRLRRLRLRRRRLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 cover7RLRLRLRRLRLRRRRLLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 192) false)
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.witness (1 / 16) false)))
          (Tree.witness (1 / 16) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (-149 / 192) true))
              (Tree.witness (-149 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-37 / 48) true)
                      (Tree.witness (-23 / 64) true))
                    (Tree.split
                      (Tree.witness (-37 / 48) true)
                      (Tree.witness (-23 / 64) true)))))
              (Tree.witness (7 / 96) false)))
          (Tree.witness (13 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-149 / 192) true)
            (Tree.split
              (Tree.witness (192 / 131) false)
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.witness (-51 / 64) true))))
          (Tree.witness (5 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 67) false)
                  (Tree.witness (-25 / 32) true))
                (Tree.witness (-51 / 64) true))
              (Tree.witness (-51 / 64) true)))
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 192) false)
                  (Tree.witness (-25 / 32) true))
                (Tree.witness (-77 / 96) true))
              (Tree.witness (-77 / 96) true))))))
    (Tree.witness (1 / 16) false))

private theorem cover7RLRLRLRRLRLRRRRLRLLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 cover7RLRLRLRRLRLRRRRLRLLLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-35 / 96) true)
      (Tree.split
        (Tree.witness (192 / 133) false)
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 17) false)
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.witness (-51 / 64) true)))
            (Tree.witness (96 / 67) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.witness (-73 / 192) true))
          (Tree.witness (-67 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 16) false)
            (Tree.witness (-73 / 192) true))
          (Tree.witness (5 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.witness (-19 / 24) true))
            (Tree.witness (96 / 65) false))
          (Tree.witness (11 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 24) true)
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.witness (-25 / 32) true)))
          (Tree.split
            (Tree.witness (-51 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-25 / 32) true))
              (Tree.witness (3 / 64) false)))))))

private theorem cover7RLRLRLRRLRLRRRRLRLLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 0 cover7RLRLRLRRLRLRRRRLRLLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRRRLRLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 (hl.symm ▸ cover7RLRLRLRRLRLRRRRLRLLL) (hr.symm ▸ cover7RLRLRLRRLRLRRRRLRLLR)

private def cover7RLRLRLRRLRLRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (11 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 16) false)
              (Tree.witness (-17 / 48) true))
            (Tree.witness (-11 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.witness (-11 / 32) true))
            (Tree.witness (-31 / 96) true))))
      (Tree.witness (1 / 24) false)))

private theorem cover7RLRLRLRRLRLRRRRLRLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 4 cover7RLRLRLRRLRLRRRRLRLRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRRRLRL : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover7RLRLRLRRLRLRRRRLRLL) (hr.symm ▸ cover7RLRLRLRRLRLRRRRLRLR)

private def cover7RLRLRLRRLRLRRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-149 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.witness (-73 / 96) true))
              (Tree.witness (-73 / 96) true)))
          (Tree.split
            (Tree.witness (-37 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.witness (-25 / 32) true)))
              (Tree.witness (11 / 192) false))))
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.witness (-51 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (-25 / 32) true))
                (Tree.witness (-51 / 64) true))
              (Tree.witness (-51 / 64) true)))))
      (Tree.witness (-19 / 24) true))
    (Tree.witness (-19 / 24) true))

private theorem cover7RLRLRLRRLRLRRRRLRRLL : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 cover7RLRLRLRRLRLRRRRLRRLLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRRRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-149 / 192) true))))
          (Tree.witness (-19 / 48) true))
        (Tree.witness (-17 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.witness (-149 / 192) true)))
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.witness (-151 / 192) true)))
          (Tree.witness (-25 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.witness (-19 / 24) true)))
          (Tree.witness (-37 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (-37 / 48) true))
              (Tree.witness (-151 / 192) true))
            (Tree.witness (-151 / 192) true))
          (Tree.witness (192 / 137) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-149 / 192) true)
                    (Tree.witness (-23 / 64) true))
                  (Tree.witness (-65 / 192) true))
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.split
                    (Tree.witness (-51 / 64) true)
                    (Tree.witness (-17 / 48) true))))
              (Tree.witness (-19 / 24) true))
            (Tree.witness (-19 / 24) true))
          (Tree.split
            (Tree.witness (192 / 137) false)
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (-25 / 32) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-151 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (-25 / 32) true))
            (Tree.witness (-25 / 32) true)))
        (Tree.split
          (Tree.witness (-19 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (-149 / 192) true))
            (Tree.witness (-25 / 32) true))))))

private theorem cover7RLRLRLRRLRLRRRRLRRLRL : Exterior false false false (⟨(0), (1 / 16), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 16), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 1 cover7RLRLRLRRLRLRRRRLRRLRLTree (by decide +kernel)

private def cover7RLRLRLRRLRLRRRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.witness (-151 / 192) true))
            (Tree.witness (-151 / 192) true))
          (Tree.witness (-3 / 8) true))
        (Tree.witness (1 / 16) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-151 / 192) true)
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.witness (-25 / 32) true)))
        (Tree.split
          (Tree.witness (-19 / 24) true)
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.witness (-149 / 192) true)))))
    (Tree.witness (-25 / 32) true))

private theorem cover7RLRLRLRRLRLRRRRLRRLRR : Exterior false false false (⟨(1 / 16), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 16), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 1 cover7RLRLRLRRLRLRRRRLRRLRRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRRRLRRLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 0 = (⟨(0), (1 / 16), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 0 = (⟨(1 / 16), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 0 (hl.symm ▸ cover7RLRLRLRRLRLRRRRLRRLRL) (hr.symm ▸ cover7RLRLRLRRLRLRRRRLRRLRR)


private theorem cover7RLRLRLRRLRLRRRRLRRL : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 = (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 = (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 (hl.symm ▸ cover7RLRLRLRRLRLRRRRLRRLL) (hr.symm ▸ cover7RLRLRLRRLRLRRRRLRRLR)

private def cover7RLRLRLRRLRLRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 16) false)
        (Tree.split
          (Tree.witness (1 / 16) false)
          (Tree.witness (-157 / 192) true)))
      (Tree.witness (1 / 24) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-151 / 192) true)
                      (Tree.witness (11 / 192) false))
                    (Tree.witness (-155 / 192) true)))
                (Tree.witness (-151 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (192 / 139) false))
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 137) false)
                      (Tree.witness (-11 / 32) true))
                    (Tree.witness (-77 / 96) true)))))
            (Tree.witness (1 / 16) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 35) false)
                      (Tree.split
                        (Tree.witness (-77 / 96) true)
                        (Tree.witness (-23 / 64) true)))
                    (Tree.witness (-51 / 64) true)))
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (-157 / 192) true))))
            (Tree.split
              (Tree.witness (11 / 192) false)
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.witness (3 / 64) false))))))
      (Tree.witness (11 / 192) false)))

private theorem cover7RLRLRLRRLRLRRRRLRRR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 4 cover7RLRLRLRRLRLRRRRLRRRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRRRLRR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover7RLRLRLRRLRLRRRRLRRL) (hr.symm ▸ cover7RLRLRLRRLRLRRRRLRRR)


private theorem cover7RLRLRLRRLRLRRRRLR : Exterior false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover7RLRLRLRRLRLRRRRLRL) (hr.symm ▸ cover7RLRLRLRRLRLRRRRLRR)


private theorem cover7RLRLRLRRLRLRRRRL : Exterior false false false (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover7RLRLRLRRLRLRRRRLL) (hr.symm ▸ cover7RLRLRLRRLRLRRRRLR)

private def cover7RLRLRLRRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 96) false)
    (Tree.split
      (Tree.witness (3 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-79 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 64) false)
              (Tree.witness (-79 / 96) true))
            (Tree.witness (-157 / 192) true)))
        (Tree.witness (5 / 192) false))))

private theorem cover7RLRLRLRRLRLRRRRR : Exterior false false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 cover7RLRLRLRRLRLRRRRRTree (by decide +kernel)


private theorem cover7RLRLRLRRLRLRRRR : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover7RLRLRLRRLRLRRRRL) (hr.symm ▸ cover7RLRLRLRRLRLRRRRR)


private theorem cover7RLRLRLRRLRLRRR : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover7RLRLRLRRLRLRRRL) (hr.symm ▸ cover7RLRLRLRRLRLRRRR)


private theorem cover7RLRLRLRRLRLRR : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover7RLRLRLRRLRLRRL) (hr.symm ▸ cover7RLRLRLRRLRLRRR)

public theorem cover7RLRLRLRRLRLRR_checked : Exterior false false false (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover7RLRLRLRRLRLRR

end CFM.Six.PhaseCover
