module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLLLLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-77 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.witness (-192 / 61) true)
            (Tree.witness (-103 / 192) true)))
        (Tree.witness (-25 / 48) true))
      (Tree.split
        (Tree.witness (-32 / 9) true)
        (Tree.witness (-29 / 64) true))))

private theorem cover2RLLLLLRLLLLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RLLLLLRLLLLLTree (by decide +kernel)

private def cover2RLLLLLRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-15 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-85 / 192) true)
                      (Tree.split
                        (Tree.witness (-139 / 192) true)
                        (Tree.witness (-43 / 96) true)))
                    (Tree.witness (-139 / 192) true)))
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.witness (-73 / 96) true)))
              (Tree.witness (-31 / 64) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-19 / 32) true)))))
      (Tree.split
        (Tree.witness (-7 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (-9 / 16) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-17 / 32) true))

private theorem cover2RLLLLLRLLLLRLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2RLLLLLRLLLLRLLTree (by decide +kernel)

private def cover2RLLLLLRLLLLRLRLLLTree : Tree :=
  (Tree.witness (-37 / 96) true)

private theorem cover2RLLLLLRLLLLRLRLLL : Exterior true false true (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 cover2RLLLLLRLLLLRLRLLLTree (by decide +kernel)

private def cover2RLLLLLRLLLLRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-77 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.witness (-37 / 48) true))
                (Tree.witness (-149 / 192) true))
              (Tree.witness (-5 / 12) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.split
                    (Tree.witness (24 / 17) false)
                    (Tree.witness (-19 / 24) true)))
                (Tree.witness (-49 / 64) true))
              (Tree.witness (-19 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.witness (-79 / 192) true))
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (-51 / 64) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.witness (-41 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 96) true)
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (-51 / 64) true))))
          (Tree.witness (-19 / 24) true))))
    (Tree.witness (-27 / 64) true))

private theorem cover2RLLLLLRLLLLRLRLLRLL : Exterior true false true (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-5 / 8), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-5 / 8), (-1), (-3 / 4)⟩ : Box) 4 cover2RLLLLLRLLLLRLRLLRLLTree (by decide +kernel)

private def cover2RLLLLLRLLLLRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.witness (-25 / 32) true)))
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-155 / 192) true)))
              (Tree.witness (-25 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-155 / 192) true)))
              (Tree.witness (-37 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (-155 / 192) true))
                (Tree.witness (-155 / 192) true))
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.witness (-51 / 64) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-51 / 64) true))
                (Tree.witness (-77 / 96) true))
              (Tree.witness (-3 / 8) true)))))
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (-51 / 64) true)))
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (1 / 24) false))))
          (Tree.split
            (Tree.witness (-51 / 64) true)
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (-53 / 64) true))
                (Tree.witness (-53 / 64) true)))))))
    (Tree.witness (-19 / 48) true))

private theorem cover2RLLLLLRLLLLRLRLLRLR : Exterior true false true (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-5 / 8), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-5 / 8), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 4 cover2RLLLLLRLLLLRLRLLRLRTree (by decide +kernel)


private theorem cover2RLLLLLRLLLLRLRLLRL : Exterior true false true (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-5 / 8), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-5 / 8), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLLRLLLLRLRLLRLL) (hr.symm ▸ cover2RLLLLLRLLLLRLRLLRLR)

private def cover2RLLLLLRLLLLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.split
              (Tree.witness (-3 / 4) true)
              (Tree.witness (-64 / 41) false)))
          (Tree.witness (-73 / 96) true))
        (Tree.witness (-49 / 64) true))
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.witness (-25 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.witness (-48 / 31) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.witness (-51 / 64) true))
                  (Tree.witness (-77 / 96) true)))
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.split
                  (Tree.witness (-8 / 5) false)
                  (Tree.witness (-25 / 32) true))))
            (Tree.witness (-51 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.witness (-13 / 32) true))
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.witness (-77 / 192) true)))
            (Tree.witness (-51 / 64) true))
          (Tree.witness (-79 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 96) true)
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (-51 / 64) true))
                (Tree.witness (-43 / 96) true))
              (Tree.split
                (Tree.witness (-192 / 119) false)
                (Tree.witness (-41 / 96) true)))))
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 32) true)
                (Tree.witness (-85 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (-157 / 192) true))
                (Tree.witness (-41 / 96) true)))
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.split
                (Tree.witness (-79 / 96) true)
                (Tree.witness (-5 / 12) true))))))))

private theorem cover2RLLLLLRLLLLRLRLLRR : Exterior true false true (⟨(0), (1 / 8), (-1 / 8), (0), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (-1 / 8), (0), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 cover2RLLLLLRLLLLRLRLLRRTree (by decide +kernel)


private theorem cover2RLLLLLRLLLLRLRLLR : Exterior true false true (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 8), (0), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLLRLLLLRLRLLRL) (hr.symm ▸ cover2RLLLLLRLLLLRLRLLRR)


private theorem cover2RLLLLLRLLLLRLRLL : Exterior true false true (⟨(0), (1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLLRLLLLRLRLLL) (hr.symm ▸ cover2RLLLLLRLLLLRLRLLR)

private def cover2RLLLLLRLLLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.split
              (Tree.witness (1 / 24) false)
              (Tree.witness (-37 / 48) true))))
        (Tree.witness (-43 / 96) true))
      (Tree.split
        (Tree.witness (11 / 192) false)
        (Tree.witness (-27 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 96) true)
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (-19 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.witness (-25 / 32) true))
            (Tree.witness (-77 / 96) true)))
        (Tree.witness (-15 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.witness (-149 / 192) true)))
          (Tree.witness (3 / 64) false))
        (Tree.witness (-79 / 192) true))))

private theorem cover2RLLLLLRLLLLRLRLRL : Exterior true false true (⟨(1 / 8), (1 / 4), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 cover2RLLLLLRLLLLRLRLRLTree (by decide +kernel)

private def cover2RLLLLLRLLLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.split
                  (Tree.witness (-77 / 96) true)
                  (Tree.witness (-79 / 192) true)))
              (Tree.witness (-19 / 24) true))
            (Tree.witness (-13 / 16) true))
          (Tree.witness (-77 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (-149 / 192) true)
                  (Tree.witness (-43 / 96) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-155 / 192) true)
                  (Tree.witness (-11 / 24) true)))))
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.witness (-151 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 24) false)
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.witness (1 / 32) false)))
            (Tree.witness (-53 / 64) true))
          (Tree.witness (-157 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 12) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 48) true)
                    (Tree.witness (-157 / 192) true))
                  (Tree.witness (-41 / 96) true))
                (Tree.split
                  (Tree.witness (7 / 192) false)
                  (Tree.witness (-5 / 12) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (-41 / 96) true))
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (-79 / 192) true)))))
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.split
              (Tree.witness (1 / 24) false)
              (Tree.witness (-79 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-155 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.witness (-51 / 64) true))
          (Tree.witness (-151 / 192) true)))
      (Tree.split
        (Tree.witness (-157 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.split
                  (Tree.witness (-27 / 32) true)
                  (Tree.witness (-13 / 32) true)))
              (Tree.witness (-53 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 32) true)
                (Tree.witness (5 / 192) false))
              (Tree.witness (-79 / 96) true))
            (Tree.witness (-27 / 32) true))))))

private theorem cover2RLLLLLRLLLLRLRLRR : Exterior true false true (⟨(1 / 8), (1 / 4), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 cover2RLLLLLRLLLLRLRLRRTree (by decide +kernel)


private theorem cover2RLLLLLRLLLLRLRLR : Exterior true false true (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLLRLLLLRLRLRL) (hr.symm ▸ cover2RLLLLLRLLLLRLRLRR)


private theorem cover2RLLLLLRLLLLRLRL : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLLRLLLLRLRLL) (hr.symm ▸ cover2RLLLLLRLLLLRLRLR)

private def cover2RLLLLLRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-43 / 96) true)
    (Tree.split
      (Tree.witness (-89 / 192) true)
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.witness (-53 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.split
                    (Tree.witness (-19 / 24) true)
                    (Tree.split
                      (Tree.witness (-161 / 192) true)
                      (Tree.witness (-23 / 48) true))))))
            (Tree.witness (-49 / 96) true))))))

private theorem cover2RLLLLLRLLLLRLRR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2RLLLLLRLLLLRLRRTree (by decide +kernel)


private theorem cover2RLLLLLRLLLLRLR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RLLLLLRLLLLRLRL) (hr.symm ▸ cover2RLLLLLRLLLLRLRR)


private theorem cover2RLLLLLRLLLLRL : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLLRLLLLRLL) (hr.symm ▸ cover2RLLLLLRLLLLRLR)

private def cover2RLLLLLRLLLLRRLTree : Tree :=
  (Tree.witness (-7 / 12) true)

private theorem cover2RLLLLLRLLLLRRL : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2RLLLLLRLLLLRRLTree (by decide +kernel)

private def cover2RLLLLLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 2) false)
                (Tree.split
                  (Tree.witness (-192 / 55) true)
                  (Tree.witness (-151 / 192) true)))
              (Tree.witness (-95 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 127) false)
                (Tree.split
                  (Tree.witness (-32 / 9) true)
                  (Tree.witness (-64 / 41) false)))
              (Tree.witness (-83 / 192) true)))
          (Tree.witness (-48 / 31) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-151 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.witness (-73 / 96) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-8 / 5) false)
              (Tree.split
                (Tree.witness (-8 / 5) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 32) true)
                    (Tree.witness (-51 / 64) true))
                  (Tree.witness (-157 / 192) true)))))
          (Tree.witness (-149 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.witness (-33 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 53) true)
                  (Tree.witness (-79 / 96) true))
                (Tree.witness (-13 / 16) true))
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.witness (-19 / 24) true)))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.split
                (Tree.witness (-96 / 25) true)
                (Tree.witness (-157 / 192) true)))))
        (Tree.witness (-77 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 96) true)
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 61) false)
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-107 / 192) true)))))
      (Tree.split
        (Tree.witness (-47 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.split
                    (Tree.witness (-43 / 96) true)
                    (Tree.witness (-157 / 192) true)))
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (-79 / 96) true)))
              (Tree.witness (-53 / 96) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover2RLLLLLRLLLLRRR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 cover2RLLLLLRLLLLRRRTree (by decide +kernel)


private theorem cover2RLLLLLRLLLLRR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLLRLLLLRRL) (hr.symm ▸ cover2RLLLLLRLLLLRRR)


private theorem cover2RLLLLLRLLLLR : Exterior true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLLRLLLLRL) (hr.symm ▸ cover2RLLLLLRLLLLRR)


private theorem cover2RLLLLLRLLLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLLRLLLLL) (hr.symm ▸ cover2RLLLLLRLLLLR)

private def cover2RLLLLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96) false)
        (Tree.witness (-11 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 55) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 96) false)
                  (Tree.witness (-83 / 192) true))
                (Tree.witness (3 / 64) false))
              (Tree.split
                (Tree.witness (48) false)
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.witness (-19 / 48) true)))))
          (Tree.witness (192) false))
        (Tree.witness (24) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 61) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-64 / 19) true))
        (Tree.split
          (Tree.witness (-101 / 192) true)
          (Tree.witness (64) false)))
      (Tree.split
        (Tree.witness (-192 / 55) true)
        (Tree.witness (24) false))))

private theorem cover2RLLLLLRLLLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RLLLLLRLLLRLTree (by decide +kernel)

private def cover2RLLLLLRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.witness (-149 / 192) true))
                (Tree.witness (-47 / 64) true))
              (Tree.witness (-15 / 32) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (192) false))
    (Tree.split
      (Tree.witness (-35 / 64) true)
      (Tree.split
        (Tree.witness (-95 / 192) true)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover2RLLLLLRLLLRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2RLLLLLRLLLRRLLTree (by decide +kernel)

private def cover2RLLLLLRLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 32) false)
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.witness (5 / 192) false)))
          (Tree.witness (5 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-151 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (48) false)))
          (Tree.split
            (Tree.witness (1 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.witness (1 / 32) false))
              (Tree.witness (1 / 64) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 6) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 32) false)
                  (Tree.witness (-51 / 64) true))
                (Tree.witness (-79 / 96) true))
              (Tree.witness (-77 / 96) true)))
          (Tree.witness (1 / 96) false))
        (Tree.witness (-157 / 192) true)))
    (Tree.witness (1 / 64) false))

private theorem cover2RLLLLLRLLLRRLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 cover2RLLLLLRLLLRRLRLTree (by decide +kernel)

private def cover2RLLLLLRLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-83 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (1 / 96) false))
                  (Tree.witness (-51 / 64) true))))
            (Tree.witness (-17 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 64) false)
                      (Tree.witness (-11 / 24) true))
                    (Tree.witness (1 / 96) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-79 / 96) true)
                      (Tree.witness (-91 / 192) true))
                    (Tree.witness (1 / 64) false))))
              (Tree.witness (1 / 192) false))
            (Tree.witness (-29 / 64) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 96) true)
                    (Tree.split
                      (Tree.witness (-41 / 48) true)
                      (Tree.witness (-43 / 96) true)))
                  (Tree.witness (-5 / 6) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 96) false)
                  (Tree.witness (-13 / 16) true))
                (Tree.witness (-161 / 192) true)))
            (Tree.witness (-15 / 32) true)))))
    (Tree.split
      (Tree.witness (192 / 5) false)
      (Tree.split
        (Tree.split
          (Tree.witness (32) false)
          (Tree.split
            (Tree.witness (-1 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (1 / 192) false))
              (Tree.witness (-1 / 96) false))))
        (Tree.witness (192 / 7) false))))

private theorem cover2RLLLLLRLLLRRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover2RLLLLLRLLLRRLRRTree (by decide +kernel)


private theorem cover2RLLLLLRLLLRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RLLLLLRLLLRRLRL) (hr.symm ▸ cover2RLLLLLRLLLRRLRR)


private theorem cover2RLLLLLRLLLRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLLRLLLRRLL) (hr.symm ▸ cover2RLLLLLRLLLRRLR)

private def cover2RLLLLLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-161 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-73 / 96) true)
                        (Tree.witness (7 / 192) false))
                      (Tree.witness (-157 / 192) true))
                    (Tree.witness (-5 / 6) true))
                  (Tree.witness (-13 / 16) true))))
            (Tree.witness (-53 / 64) true))
          (Tree.witness (-163 / 192) true))
        (Tree.witness (-79 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.witness (192 / 7) false))
                (Tree.witness (-25 / 48) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 13) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-155 / 192) true))
                (Tree.witness (-9 / 16) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-13 / 16) true)
                (Tree.witness (-49 / 96) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (192 / 7) false)
          (Tree.split
            (Tree.witness (192 / 7) false)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover2RLLLLLRLLLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover2RLLLLLRLLLRRRTree (by decide +kernel)


private theorem cover2RLLLLLRLLLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLLRLLLRRL) (hr.symm ▸ cover2RLLLLLRLLLRRR)


private theorem cover2RLLLLLRLLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLLRLLLRL) (hr.symm ▸ cover2RLLLLLRLLLRR)


private theorem cover2RLLLLLRLLL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLLRLLLL) (hr.symm ▸ cover2RLLLLLRLLLR)

private def cover2RLLLLLRLLRTree : Tree :=
  (Tree.witness (-23 / 48) true)

private theorem cover2RLLLLLRLLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2RLLLLLRLLRTree (by decide +kernel)


private theorem cover2RLLLLLRLL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLLLLLRLLL) (hr.symm ▸ cover2RLLLLLRLLR)

public theorem cover2RLLLLLRLL_checked : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := cover2RLLLLLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLRLTree : Tree :=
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
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              Tree.localLeaf))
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
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLRRTree : Tree :=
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
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                Tree.localLeaf
                (Tree.witness (25000000 / 5300587) true)))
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
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRLTree : Tree :=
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRLTree : Tree :=
  (Tree.witness (-192 / 149) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRLTree : Tree :=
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
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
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
            (Tree.witness (-60607241 / 100000000) true)))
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
                  (Tree.witness (-1638027 / 6250000) true))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-192 / 149) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.witness (-192 / 149) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLRTree : Tree :=
  (Tree.split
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
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLLLTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLLRTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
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
                      (Tree.witness (-1638027 / 6250000) true))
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
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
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
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRR_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (65 / 256), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLLLTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-59 / 96) true)
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true))))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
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
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLLRTree : Tree :=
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
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (29 / 192) false))))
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-48 / 37) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-59 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-48 / 37) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLRTree : Tree :=
  (Tree.split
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

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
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
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true))))))
            (Tree.witness (-48 / 37) false))))
      (Tree.witness (-1638027 / 6250000) true))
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
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-48 / 37) false)))))
              (Tree.witness (29 / 192) false))
            (Tree.witness (-192 / 149) false))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRL_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-31 / 48) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-9 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-13 / 48) true))
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.witness (-9 / 32) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.witness (-53 / 192) true)))
                (Tree.witness (-41 / 64) true)))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-9 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-121 / 192) true)))
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-61 / 96) true)))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-61 / 96) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.witness (-55 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-61 / 96) true)))
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-41 / 64) true)))))
      (Tree.witness (-41 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLRR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (9 / 64) false)))
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-41 / 64) true)))
              (Tree.witness (-121 / 192) true)))
          (Tree.witness (9 / 64) false))
        (Tree.witness (-61 / 96) true))
      (Tree.witness (-61 / 96) true))
    (Tree.witness (-41 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-61 / 96) true)))
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-61 / 96) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-96 / 73) false)))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-121 / 192) true)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-61 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (7 / 48) false))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-41 / 64) true)))
      (Tree.witness (-9 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-53 / 192) true))
              (Tree.witness (9 / 64) false))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-41 / 64) true))))))
        (Tree.witness (7 / 48) false))
      (Tree.witness (-9 / 32) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-61 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-55 / 192) true)))))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.witness (-121 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-41 / 64) true))
        (Tree.witness (-31 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-13 / 48) true))))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-41 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLRR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-43 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (9 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-61 / 96) true))))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.witness (-53 / 192) true)))
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-41 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-61 / 96) true))
        (Tree.witness (-61 / 96) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-41 / 64) true)))
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-41 / 64) true))))
            (Tree.witness (-31 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-31 / 48) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true)))))
          (Tree.witness (-61 / 96) true))
        (Tree.witness (-61 / 96) true))
      (Tree.witness (-41 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRLTree : Tree :=
  (Tree.witness (-125 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-61 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-55 / 192) true))))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-121 / 192) true))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-41 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-41 / 64) true))))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-41 / 64) true))
        (Tree.witness (-31 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-13 / 48) true)))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-53 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-41 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-41 / 64) true))
        (Tree.witness (-41 / 64) true)))
    (Tree.split
      (Tree.witness (-125 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-61 / 96) true))
        (Tree.witness (-41 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.witness (-125 / 192) true)
        (Tree.witness (192 / 43) true)))
    (Tree.witness (-31 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (9 / 64) false))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-41 / 64) true))))
      (Tree.witness (-31 / 48) true))
    (Tree.witness (-125 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRRTree : Tree :=
  (Tree.witness (-31 / 48) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLRTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-41 / 64) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (13 / 96) false)))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-125 / 192) true)))
            (Tree.witness (-61 / 96) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-125 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-29 / 96) true))
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-19 / 64) true)))))
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-19 / 64) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-19 / 64) true))
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-19 / 64) true))
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-7 / 24) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-121 / 192) true)))
              (Tree.witness (-19 / 64) true))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-61 / 96) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-19 / 64) true))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-7 / 24) true))))
        (Tree.witness (192 / 43) true)))
    (Tree.witness (-19 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (-41 / 64) true)
                        (Tree.witness (-55 / 192) true)))))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-61 / 96) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.split
                        (Tree.witness (-31 / 48) true)
                        (Tree.witness (-55 / 192) true))))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-31 / 48) true)))
              (Tree.witness (192 / 43) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-7 / 24) true))))
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-41 / 64) true))))))))
    (Tree.witness (-7 / 24) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (43 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (43 / 64), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-9 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 8) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-55 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-55 / 192) true)
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-29 / 96) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (43 / 64), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (43 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.split
                        (Tree.witness (-31 / 48) true)
                        (Tree.witness (-55 / 192) true)))
                    (Tree.witness (-41 / 64) true)))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-55 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.witness (-9 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-41 / 64) true)))))
          (Tree.witness (-61 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (-55 / 192) true)))
          (Tree.witness (-41 / 64) true))
        (Tree.witness (-41 / 64) true)))
    (Tree.split
      (Tree.witness (-55 / 192) true)
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-19 / 64) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (43 / 64), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (43 / 64), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (43 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (43 / 64), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-61 / 96) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-19 / 64) true))
                (Tree.witness (9 / 64) false)))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-61 / 96) true))
        (Tree.witness (-59 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-19 / 64) true))
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-19 / 64) true)))
              (Tree.witness (-41 / 64) true)))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-31 / 48) true)))
        (Tree.witness (-29 / 96) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-19 / 64) true))
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-19 / 64) true)))
              (Tree.witness (-121 / 192) true))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-61 / 96) true))
        (Tree.witness (-7 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-41 / 64) true))
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-7 / 24) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-41 / 64) true))
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-55 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (-31 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-7 / 24) true))
                (Tree.witness (13 / 96) false))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true)))
        (Tree.witness (-55 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-121 / 192) true)))
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.witness (-61 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLR

end CFM.Six.PhaseCover
