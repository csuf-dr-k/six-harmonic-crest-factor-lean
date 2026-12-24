module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLLLLLRLLLLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (-155 / 192) true))
                (Tree.witness (-161 / 192) true))
              (Tree.witness (-27 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (192 / 145) false))
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-161 / 192) true))))
          (Tree.split
            (Tree.witness (1 / 24) false)
            (Tree.witness (-17 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 6) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.witness (-79 / 96) true))
              (Tree.witness (-53 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (-55 / 64) true))
              (Tree.witness (-55 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (-161 / 192) true)))
              (Tree.witness (3 / 64) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 6) true)
          (Tree.split
            (Tree.witness (-83 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.witness (-27 / 32) true))
                (Tree.witness (-83 / 96) true))
              (Tree.witness (-167 / 192) true))))
        (Tree.witness (-41 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 64) false)
        (Tree.witness (-41 / 48) true))
      (Tree.witness (-169 / 192) true)))

private theorem cover2RRLLLLLLRLLLLLLLLLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-7 / 8)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-7 / 8)⟩ : Box) 0 cover2RRLLLLLLRLLLLLLLLLLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.witness (4 / 3) false))
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 16) true)
                    (Tree.witness (-71 / 192) true))
                  (Tree.witness (-161 / 192) true))))
            (Tree.witness (-19 / 48) true))
          (Tree.witness (-71 / 192) true)))
      (Tree.split
        (Tree.witness (96 / 73) false)
        (Tree.split
          (Tree.witness (64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.witness (-41 / 48) true))
            (Tree.witness (192 / 145) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (-27 / 32) true)))
              (Tree.witness (-79 / 96) true))
            (Tree.witness (-37 / 96) true))
          (Tree.witness (-23 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (-41 / 48) true))
              (Tree.witness (-41 / 48) true))
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.witness (-27 / 32) true))))
          (Tree.split
            (Tree.witness (1 / 24) false)
            (Tree.witness (-37 / 96) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 64) true)
            (Tree.witness (64 / 47) false))
          (Tree.split
            (Tree.witness (-83 / 96) true)
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.witness (-55 / 64) true))))
        (Tree.split
          (Tree.witness (-27 / 32) true)
          (Tree.split
            (Tree.witness (-169 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.witness (-55 / 64) true))
                (Tree.witness (-7 / 8) true))
              (Tree.witness (-7 / 8) true)))))))

private theorem cover2RRLLLLLLRLLLLLLLLLLR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4)⟩ : Box) 0 cover2RRLLLLLLRLLLLLLLLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLLLLLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) 4 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) 4 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRLLLLLLLLLLL) (hr.symm ▸ cover2RRLLLLLLRLLLLLLLLLLR)

private def cover2RRLLLLLLRLLLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 192) true)
        (Tree.split
          (Tree.witness (1 / 24) false)
          (Tree.split
            (Tree.witness (-163 / 192) true)
            (Tree.witness (1 / 48) false))))
      (Tree.witness (1 / 48) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-73 / 192) true)
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (-55 / 64) true)))
                (Tree.witness (3 / 64) false))
              (Tree.witness (-23 / 64) true))
            (Tree.witness (-23 / 64) true))))
      (Tree.witness (1 / 24) false)))

private theorem cover2RRLLLLLLRLLLLLLLLLR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 4 cover2RRLLLLLLRLLLLLLLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLLLLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRLLLLLLLLLL) (hr.symm ▸ cover2RRLLLLLLRLLLLLLLLLR)

private def cover2RRLLLLLLRLLLLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-79 / 96) true)
          (Tree.split
            (Tree.witness (-41 / 48) true)
            (Tree.split
              (Tree.witness (-96 / 59) false)
              (Tree.witness (-41 / 48) true))))
        (Tree.witness (-163 / 192) true))
      (Tree.witness (-167 / 192) true))
    (Tree.witness (-167 / 192) true))

private theorem cover2RRLLLLLLRLLLLLLLLRLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8)⟩ : Box) 0 cover2RRLLLLLLRLLLLLLLLRLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-155 / 192) true)
                    (Tree.split
                      (Tree.witness (-161 / 192) true)
                      (Tree.witness (-73 / 192) true)))
                  (Tree.witness (-5 / 6) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-161 / 192) true))
                (Tree.witness (-163 / 192) true)))
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (-155 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.witness (-96 / 59) false)))
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (-163 / 192) true)))
            (Tree.witness (-25 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 16) true)
            (Tree.split
              (Tree.witness (-64 / 39) false)
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (-161 / 192) true))))
          (Tree.split
            (Tree.witness (-96 / 59) false)
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (-53 / 64) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-27 / 32) true)
            (Tree.witness (96 / 73) false))
          (Tree.split
            (Tree.witness (-27 / 32) true)
            (Tree.split
              (Tree.witness (48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 6) true)
                    (Tree.witness (-3 / 8) true))
                  (Tree.witness (-41 / 48) true))
                (Tree.witness (-167 / 192) true)))))
        (Tree.split
          (Tree.witness (-161 / 192) true)
          (Tree.split
            (Tree.witness (-167 / 192) true)
            (Tree.split
              (Tree.witness (-32 / 19) false)
              (Tree.witness (-83 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-163 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.witness (-161 / 192) true))
              (Tree.witness (-161 / 192) true)))
          (Tree.split
            (Tree.witness (-41 / 48) true)
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.witness (-5 / 6) true))))
        (Tree.witness (-5 / 6) true))
      (Tree.witness (-83 / 96) true)))

private theorem cover2RRLLLLLLRLLLLLLLLRLR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4)⟩ : Box) 0 cover2RRLLLLLLRLLLLLLLLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLLLLLRL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) 4 = (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1), (-7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) 4 = (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-7 / 8), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRLLLLLLLLRLL) (hr.symm ▸ cover2RRLLLLLLRLLLLLLLLRLR)

private def cover2RRLLLLLLRLLLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 64) false)
          (Tree.witness (-64 / 39) false))
        (Tree.witness (-167 / 192) true))
      (Tree.witness (-7 / 8) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.witness (-192 / 113) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (-7 / 8) true))
                (Tree.witness (-169 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.split
                      (Tree.witness (64 / 49) false)
                      (Tree.witness (-35 / 96) true))))
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (-167 / 192) true))))
            (Tree.split
              (Tree.witness (7 / 192) false)
              (Tree.witness (-71 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.split
                (Tree.witness (-192 / 115) false)
                (Tree.witness (-167 / 192) true)))
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-43 / 48) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (-167 / 192) true)))
            (Tree.witness (-23 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 8) true)
            (Tree.witness (1 / 64) false))
          (Tree.witness (-57 / 64) true)))))

private theorem cover2RRLLLLLLRLLLLLLLLRR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 4 cover2RRLLLLLLRLLLLLLLLRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLLLLLR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 3 = (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRLLLLLLLLRL) (hr.symm ▸ cover2RRLLLLLLRLLLLLLLLRR)


private theorem cover2RRLLLLLLRLLLLLLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRLLLLLLLLL) (hr.symm ▸ cover2RRLLLLLLRLLLLLLLLR)

private def cover2RRLLLLLLRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 8) true)
        (Tree.split
          (Tree.witness (96 / 73) false)
          (Tree.witness (-7 / 8) true)))
      (Tree.split
        (Tree.witness (-57 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 49) false)
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.witness (-11 / 32) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-169 / 192) true)
                  (Tree.witness (96 / 73) false))
                (Tree.split
                  (Tree.witness (-7 / 8) true)
                  (Tree.split
                    (Tree.witness (192 / 149) false)
                    (Tree.split
                      (Tree.witness (-23 / 64) true)
                      (Tree.witness (-29 / 32) true))))))
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.witness (-43 / 48) true)))
          (Tree.witness (-57 / 64) true))))
    (Tree.split
      (Tree.witness (-41 / 48) true)
      (Tree.split
        (Tree.witness (-29 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 64) true)
                (Tree.split
                  (Tree.witness (-173 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (-43 / 48) true))
                    (Tree.witness (-173 / 192) true))))
              (Tree.witness (-85 / 96) true))
            (Tree.witness (-29 / 32) true))
          (Tree.witness (-175 / 192) true)))))

private theorem cover2RRLLLLLLRLLLLLLLR : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 2 cover2RRLLLLLLRLLLLLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRLLLLLLLL) (hr.symm ▸ cover2RRLLLLLLRLLLLLLLR)

private def cover2RRLLLLLLRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-169 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.witness (-161 / 192) true))
              (Tree.witness (-7 / 8) true))
            (Tree.witness (-167 / 192) true)))
        (Tree.witness (1 / 96) false))
      (Tree.split
        (Tree.witness (-83 / 96) true)
        (Tree.witness (1 / 64) false)))
    (Tree.witness (-29 / 32) true))

private theorem cover2RRLLLLLLRLLLLLLR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 1 cover2RRLLLLLLRLLLLLLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRLLLLLLL) (hr.symm ▸ cover2RRLLLLLLRLLLLLLR)

private def cover2RRLLLLLLRLLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 73) false)
        (Tree.split
          (Tree.witness (-5 / 12) true)
          (Tree.witness (48 / 37) false)))
      (Tree.witness (-83 / 192) true))
    (Tree.witness (-3 / 8) true))

private theorem cover2RRLLLLLLRLLLLLRLLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLRLLLLLRLLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.witness (192 / 145) false)
          (Tree.split
            (Tree.witness (64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.witness (-53 / 64) true))
                  (Tree.witness (-41 / 48) true)))
              (Tree.witness (192 / 145) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.witness (-157 / 192) true))
              (Tree.witness (-43 / 96) true))
            (Tree.witness (-19 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 143) false)
                (Tree.witness (-41 / 48) true))
              (Tree.witness (64 / 47) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (-55 / 64) true))
                (Tree.witness (-55 / 64) true))
              (Tree.witness (64 / 49) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.split
                (Tree.witness (192 / 143) false)
                (Tree.witness (-161 / 192) true)))
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (96 / 73) false))
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (-167 / 192) true))))))))
    (Tree.witness (-83 / 192) true))

private theorem cover2RRLLLLLLRLLLLLRLLRL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLLLLRLLRLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (24 / 19) false))
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-163 / 192) true)
                      (Tree.witness (-73 / 192) true))
                    (Tree.witness (-167 / 192) true))))
              (Tree.witness (-77 / 192) true))
            (Tree.witness (-37 / 96) true))))
      (Tree.split
        (Tree.witness (-13 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.split
                    (Tree.witness (-73 / 192) true)
                    (Tree.witness (-7 / 8) true)))
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (-57 / 64) true)))
              (Tree.witness (-77 / 192) true))
            (Tree.witness (-73 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (-85 / 96) true))
                (Tree.witness (-85 / 96) true))
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (-7 / 8) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (-57 / 64) true))
              (Tree.witness (-77 / 192) true))))))
    (Tree.witness (-41 / 96) true))

private theorem cover2RRLLLLLLRLLLLLRLLRR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLLLLRLLRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLLRLLR : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRLLLLLRLLRL) (hr.symm ▸ cover2RRLLLLLLRLLLLLRLLRR)


private theorem cover2RRLLLLLLRLLLLLRLL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRLLLLLRLLL) (hr.symm ▸ cover2RRLLLLLLRLLLLLRLLR)

private def cover2RRLLLLLLRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 71) false)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 25) false)
              (Tree.split
                (Tree.witness (48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 19) false)
                    (Tree.witness (-29 / 32) true))
                  (Tree.witness (-71 / 192) true))))
            (Tree.witness (32 / 25) false)))
        (Tree.witness (192 / 143) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 73) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 37) false)
              (Tree.witness (-55 / 64) true))
            (Tree.witness (-7 / 8) true)))
        (Tree.witness (96 / 71) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 155) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 37) false)
                    (Tree.witness (-85 / 96) true))
                  (Tree.witness (96 / 73) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-71 / 192) true)
                        (Tree.witness (-192 / 113) false))
                      (Tree.witness (24 / 19) false))
                    (Tree.witness (-85 / 96) true))
                  (Tree.witness (24 / 19) false))))
            (Tree.witness (192 / 155) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-57 / 64) true)
                  (Tree.witness (64 / 49) false))
                (Tree.split
                  (Tree.witness (-43 / 48) true)
                  (Tree.split
                    (Tree.witness (32 / 25) false)
                    (Tree.split
                      (Tree.witness (-37 / 96) true)
                      (Tree.witness (-175 / 192) true)))))
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.split
                  (Tree.witness (-175 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-73 / 192) true)
                      (Tree.witness (-29 / 32) true))
                    (Tree.witness (-29 / 32) true)))))
            (Tree.witness (-173 / 192) true)))
        (Tree.witness (16 / 13) false))))

private theorem cover2RRLLLLLLRLLLLLRLR : Exterior true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 cover2RRLLLLLLRLLLLLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLLRL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRLLLLLRLL) (hr.symm ▸ cover2RRLLLLLLRLLLLLRLR)

private def cover2RRLLLLLLRLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.witness (-7 / 8) true))
                (Tree.witness (96 / 71) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 64) true)
                (Tree.witness (64 / 47) false))
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.split
                    (Tree.witness (-79 / 192) true)
                    (Tree.witness (-169 / 192) true)))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 64) false)
                (Tree.witness (-5 / 12) true))
              (Tree.witness (1 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.witness (-79 / 192) true))
              (Tree.witness (1 / 96) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-161 / 192) true)
              (Tree.witness (1 / 64) false))
            (Tree.witness (-83 / 96) true))))
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.witness (64 / 49) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.split
            (Tree.witness (5 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.witness (-37 / 96) true))
              (Tree.witness (-71 / 192) true))))
        (Tree.witness (0) false))
      (Tree.witness (-77 / 192) true)))

private theorem cover2RRLLLLLLRLLLLLRRLL : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLRLLLLLRRLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (-41 / 48) true))
              (Tree.witness (-7 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (-55 / 64) true))
              (Tree.witness (-41 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.witness (-83 / 192) true))
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.witness (-27 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 6) true)
            (Tree.split
              (Tree.witness (-85 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (-7 / 8) true))
                (Tree.witness (-7 / 8) true))))
          (Tree.witness (-83 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.witness (-55 / 64) true)))
            (Tree.witness (1 / 64) false))
          (Tree.witness (-55 / 64) true))
        (Tree.witness (-85 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 64) true)
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-169 / 192) true)))
              (Tree.witness (-89 / 192) true)))))
      (Tree.split
        (Tree.witness (-85 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-161 / 192) true)
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (-169 / 192) true))
                (Tree.witness (-169 / 192) true))
              (Tree.witness (-85 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.witness (-15 / 32) true))
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.witness (-43 / 96) true)))))))

private theorem cover2RRLLLLLLRLLLLLRRLRL : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLLLLRRLRLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.witness (-27 / 64) true))
            (Tree.witness (-19 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-57 / 64) true)
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.witness (-169 / 192) true)))
            (Tree.witness (1 / 192) false))
          (Tree.split
            (Tree.witness (-7 / 8) true)
            (Tree.witness (1 / 64) false))))
      (Tree.witness (1 / 192) false))
    (Tree.split
      (Tree.witness (-79 / 192) true)
      (Tree.split
        (Tree.witness (-7 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (-7 / 16) true))
            (Tree.witness (-77 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 96) true)
              (Tree.witness (-7 / 16) true))
            (Tree.witness (1 / 64) false))))))

private theorem cover2RRLLLLLLRLLLLLRRLRR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLLLLRRLRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLLRRLR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRLLLLLRRLRL) (hr.symm ▸ cover2RRLLLLLLRLLLLLRRLRR)


private theorem cover2RRLLLLLLRLLLLLRRL : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRLLLLLRRLL) (hr.symm ▸ cover2RRLLLLLLRLLLLLRRLR)

private def cover2RRLLLLLLRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 71) false)
              (Tree.witness (-167 / 192) true))
            (Tree.witness (-43 / 48) true))
          (Tree.witness (-173 / 192) true))
        (Tree.witness (96 / 71) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-175 / 192) true)
                  (Tree.witness (192 / 143) false))
                (Tree.witness (1 / 96) false))
              (Tree.witness (-57 / 64) true))
            (Tree.witness (-89 / 96) true))
          (Tree.witness (-89 / 96) true))
        (Tree.split
          (Tree.witness (48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.split
                (Tree.witness (64 / 49) false)
                (Tree.witness (1 / 64) false)))
            (Tree.witness (192 / 149) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-85 / 96) true)
        (Tree.split
          (Tree.witness (48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 49) false)
              (Tree.witness (-167 / 192) true))
            (Tree.witness (-57 / 64) true))))
      (Tree.split
        (Tree.witness (-29 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 151) false)
                    (Tree.witness (-173 / 192) true))
                  (Tree.witness (-5 / 12) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 96) true)
                  (Tree.witness (64 / 49) false))
                (Tree.split
                  (Tree.witness (-57 / 64) true)
                  (Tree.witness (-19 / 48) true))))
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.witness (-57 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (96 / 73) false))
                (Tree.split
                  (Tree.witness (-179 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 48) true)
                    (Tree.witness (-175 / 192) true))))
              (Tree.witness (-57 / 64) true))
            (Tree.witness (-89 / 96) true))))))

private theorem cover2RRLLLLLLRLLLLLRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 2 cover2RRLLLLLLRLLLLLRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLLRR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRLLLLLRRL) (hr.symm ▸ cover2RRLLLLLLRLLLLLRRR)


private theorem cover2RRLLLLLLRLLLLLR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRLLLLLRL) (hr.symm ▸ cover2RRLLLLLLRLLLLLRR)


private theorem cover2RRLLLLLLRLLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRLLLLLL) (hr.symm ▸ cover2RRLLLLLLRLLLLLR)

private def cover2RRLLLLLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (5 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 64) true)
                      (Tree.witness (32 / 25) false))
                    (Tree.witness (-67 / 192) true))
                  (Tree.split
                    (Tree.witness (-173 / 192) true)
                    (Tree.witness (-1 / 3) true))))
              (Tree.witness (1 / 96) false)))
          (Tree.witness (-61 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-175 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 12) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-35 / 96) true)
                          (Tree.witness (-11 / 12) true))
                        (Tree.witness (-11 / 12) true)))
                    (Tree.witness (-11 / 32) true)))
                (Tree.witness (-175 / 192) true))
              (Tree.witness (-89 / 96) true)))
          (Tree.witness (0) false))))
    (Tree.witness (0) false))

private theorem cover2RRLLLLLLRLLLLRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 0 cover2RRLLLLLLRLLLLRLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-25 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.witness (64 / 53) false))
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 19) false)
                  (Tree.witness (-35 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 16) true)
                    (Tree.witness (32 / 25) false))
                  (Tree.witness (-17 / 48) true)))))
          (Tree.witness (-71 / 192) true))
        (Tree.witness (-73 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-35 / 96) true)
                      (Tree.split
                        (Tree.witness (-73 / 192) true)
                        (Tree.witness (-175 / 192) true)))
                    (Tree.witness (-37 / 96) true))
                  (Tree.witness (-37 / 96) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 155) false)
                  (Tree.witness (-23 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 32) true)
                    (Tree.witness (96 / 77) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-71 / 192) true)
                        (Tree.witness (-179 / 192) true))
                      (Tree.witness (-15 / 16) true))
                    (Tree.witness (-35 / 96) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 12) true)
                    (Tree.split
                      (Tree.witness (-73 / 192) true)
                      (Tree.witness (-175 / 192) true)))
                  (Tree.witness (-3 / 8) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (1 / 96) false))
                (Tree.witness (-179 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.witness (96 / 77) false))
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.witness (192 / 157) false)
                (Tree.split
                  (Tree.witness (192 / 155) false)
                  (Tree.witness (-3 / 8) true))))))
        (Tree.witness (-35 / 96) true))))

private theorem cover2RRLLLLLLRLLLLRRL : Exterior true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover2RRLLLLLLRLLLLRRLTree (by decide +kernel)

private def cover2RRLLLLLLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-71 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 192) false)
          (Tree.witness (-13 / 32) true))
        (Tree.witness (-19 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.witness (96 / 77) false)
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.witness (-73 / 192) true))))
            (Tree.witness (0) false)))
        (Tree.witness (-1 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 12) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 96) false)
                    (Tree.witness (-5 / 12) true))
                  (Tree.witness (-13 / 32) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 16) true)
                    (Tree.witness (192 / 149) false))
                  (Tree.witness (-35 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.witness (192 / 155) false))
                  (Tree.witness (1 / 64) false))))
            (Tree.witness (1 / 64) false)))
        (Tree.witness (-1 / 64) false))))

private theorem cover2RRLLLLLLRLLLLRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover2RRLLLLLLRLLLLRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLLLRR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRLLLLRRL) (hr.symm ▸ cover2RRLLLLLLRLLLLRRR)


private theorem cover2RRLLLLLLRLLLLR : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRLLLLRL) (hr.symm ▸ cover2RRLLLLLLRLLLLRR)


private theorem cover2RRLLLLLLRLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRLLLLL) (hr.symm ▸ cover2RRLLLLLLRLLLLR)

public theorem cover2RRLLLLLLRLLLL_checked : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := cover2RRLLLLLLRLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRLTree : Tree :=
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
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (15679283 / 100000000) false)))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (25000000 / 5300587) true))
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
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (192 / 41) true)))))
            (Tree.witness (-192 / 149) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-48 / 37) false)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-192 / 149) false))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLLTree : Tree :=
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
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-192 / 149) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-48 / 37) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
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
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-192 / 149) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-48 / 37) false)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-192 / 149) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (192 / 41) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (5 / 32) false)))
          (Tree.witness (192 / 41) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (531 / 1024), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (531 / 1024), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-1638027 / 6250000) true)))))))
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (-39 / 64) true)))))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (192 / 41) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))
            (Tree.witness (-48 / 37) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (151 / 256), (605 / 1024), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (151 / 256), (605 / 1024), (135 / 512), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 149) false)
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-48 / 37) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (605 / 1024), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (605 / 1024), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (151 / 256), (605 / 1024), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (605 / 1024), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (531 / 1024), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (531 / 1024), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (192 / 41) true))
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true))
                      (Tree.witness (5 / 32) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-39 / 64) true))
                        (Tree.witness (-39 / 64) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (5 / 32) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (5 / 32) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRRTree : Tree :=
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
                (Tree.witness (-192 / 149) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (192 / 41) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (192 / 41) true))))))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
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
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLR
private def cover5LLRRRRRRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.witness (-49 / 96) true))
              (Tree.witness (-109 / 192) true))
            (Tree.witness (-49 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 121) false)
                    (Tree.split
                      (Tree.witness (-192 / 143) false)
                      (Tree.witness (64 / 39) false)))
                  (Tree.witness (-64 / 47) false))
                (Tree.witness (96 / 23) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-73 / 192) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-47 / 96) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-64 / 47) false)
                          (Tree.witness (192 / 47) true))
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.split
                                (Tree.witness (-60607241 / 100000000) true)
                                (Tree.witness (-73 / 192) true)))
                            (Tree.witness (-60607241 / 100000000) true))
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.witness (-73 / 192) true)))
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-37 / 96) true))))
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (64 / 39) false)
              (Tree.witness (-77 / 192) true))))
        (Tree.split
          (Tree.witness (-109 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (192 / 121) false))
              (Tree.witness (-53 / 96) true)))))
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (96 / 23) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-5 / 12) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-97 / 192) true)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-37 / 64) true)))

private theorem cover5LLRRRRRRRRRRRLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 cover5LLRRRRRRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 24) true)
      (Tree.witness (192 / 47) true))
    (Tree.witness (-101 / 192) true))

private theorem cover5LLRRRRRRRRRRRLR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) 0 cover5LLRRRRRRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRRRRRLR)

private def cover5LLRRRRRRRRRRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 23) false)
        (Tree.split
          (Tree.witness (4) true)
          (Tree.witness (-64 / 47) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 48) true)
                      (Tree.witness (-32 / 23) false))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.witness (4) true))
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.split
                      (Tree.witness (-35 / 96) true)
                      (Tree.split
                        (Tree.witness (-192 / 139) false)
                        (Tree.witness (-25 / 64) true)))))))
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (48 / 31) false))
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 49) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 139) false)
                          (Tree.split
                            (Tree.witness (-11 / 32) true)
                            (Tree.witness (4) true)))
                        (Tree.witness (-23 / 64) true)))
                    (Tree.witness (-24 / 17) false))))))
          (Tree.witness (-192 / 139) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.witness (-65 / 96) true))
              (Tree.witness (4) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-192 / 137) false)))))
    (Tree.split
      (Tree.witness (96 / 61) false)
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.witness (48 / 31) false))))

private theorem cover5LLRRRRRRRRRRRRLLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 cover5LLRRRRRRRRRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32 / 23) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 137) false)
                        (Tree.witness (-67 / 192) true))
                      (Tree.split
                        (Tree.witness (-32 / 23) false)
                        (Tree.witness (-11 / 32) true)))
                    (Tree.witness (-32 / 23) false)))))
            (Tree.witness (-64 / 45) false))
          (Tree.witness (-64 / 47) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.split
                (Tree.witness (64 / 41) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 49) true)
                    (Tree.witness (-192 / 137) false))
                  (Tree.witness (192 / 47) true))))
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 2) false)
                      (Tree.witness (-192 / 133) false))
                    (Tree.witness (-32 / 23) false))
                  (Tree.witness (96 / 25) true)))))
          (Tree.witness (-32 / 23) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.witness (96 / 61) false))
      (Tree.split
        (Tree.witness (-65 / 192) true)
        (Tree.split
          (Tree.witness (48 / 31) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 31) false)
                    (Tree.witness (-32 / 23) false))
                  (Tree.witness (192 / 49) true)))
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.witness (-96 / 67) false)
              (Tree.witness (48 / 31) false)))))))

private theorem cover5LLRRRRRRRRRRRRLLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 cover5LLRRRRRRRRRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLLLLR)

private def cover5LLRRRRRRRRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 47) false)
      (Tree.split
        (Tree.witness (-192 / 137) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.witness (-192 / 139) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.witness (-89 / 192) true))
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.witness (-73 / 192) true)))
            (Tree.witness (-24 / 17) false)))))
    (Tree.witness (-96 / 67) false))

private theorem cover5LLRRRRRRRRRRRRLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 cover5LLRRRRRRRRRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLLLR)

private def cover5LLRRRRRRRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 23) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (-48 / 35) false))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.witness (192 / 47) true))
                (Tree.witness (-64 / 45) false)))
            (Tree.witness (64 / 15) true)))
        (Tree.witness (4) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-2 / 3) true))))
      (Tree.split
        (Tree.witness (-64 / 45) false)
        (Tree.split
          (Tree.witness (32 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.witness (-192 / 131) false))
              (Tree.witness (-24 / 17) false))
            (Tree.witness (4) true))))))

private theorem cover5LLRRRRRRRRRRRRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 cover5LLRRRRRRRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLLR)

private def cover5LLRRRRRRRRRRRRLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.witness (-61 / 96) true)))
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-32 / 23) false)
                    (Tree.witness (-43 / 64) true)))
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.split
                    (Tree.witness (-192 / 139) false)
                    (Tree.split
                      (Tree.witness (-1 / 3) true)
                      (Tree.witness (-11 / 16) true)))))
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-11 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 48) true)
                      (Tree.witness (-2 / 3) true))
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-3 / 8) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (192 / 49) true))
                    (Tree.split
                      (Tree.witness (-65 / 192) true)
                      (Tree.witness (-11 / 16) true)))
                  (Tree.witness (-35 / 96) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-73 / 192) true))
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (-23 / 64) true)))))
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-73 / 192) true))
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (-35 / 96) true)))
              (Tree.witness (-131 / 192) true))))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-64 / 45) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRRRRRRLRLLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 cover5LLRRRRRRRRRRRRLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRRRLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-131 / 192) true))
          (Tree.witness (-133 / 192) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRRRRRRLRLLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 cover5LLRRRRRRRRRRRRLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLLLLR)

private def cover5LLRRRRRRRRRRRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRRRRRRLRLLLLR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 cover5LLRRRRRRRRRRRRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRLLLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLLLR)

private def cover5LLRRRRRRRRRRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25 / 64) true)
      (Tree.split
        (Tree.witness (96 / 25) true)
        (Tree.split
          (Tree.witness (-35 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-43 / 64) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-79 / 192) true)))))
    (Tree.split
      (Tree.witness (-77 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-5 / 12) true)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRRRRRRLRLLLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 cover5LLRRRRRRRRRRRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRLLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLLR)

private def cover5LLRRRRRRRRRRRRLRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 137) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.witness (-192 / 137) false))
          (Tree.witness (-45 / 64) true)))
      (Tree.witness (-65 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.split
                        (Tree.witness (-65 / 96) true)
                        (Tree.witness (-65 / 192) true)))
                    (Tree.witness (-2 / 3) true)))
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-131 / 192) true)))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-65 / 96) true)
                      (Tree.split
                        (Tree.witness (-45 / 64) true)
                        (Tree.witness (-1 / 3) true)))
                    (Tree.witness (-67 / 96) true))))
              (Tree.witness (-11 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.witness (-65 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-35 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-11 / 32) true)))
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (-67 / 96) true))))))))

private theorem cover5LLRRRRRRRRRRRRLRLLRLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRRRLRLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRRRLRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 137) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.witness (-45 / 64) true)))
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.witness (-67 / 96) true))))
          (Tree.witness (-45 / 64) true))
        (Tree.witness (-137 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-67 / 96) true)
                        (Tree.witness (-21 / 64) true))
                      (Tree.split
                        (Tree.witness (-67 / 96) true)
                        (Tree.witness (-21 / 64) true)))
                    (Tree.witness (-133 / 192) true))))
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-67 / 96) true)
                        (Tree.witness (-21 / 64) true))
                      (Tree.witness (-96 / 67) false))
                    (Tree.witness (-192 / 137) false))))
              (Tree.witness (-65 / 192) true)))
          (Tree.witness (-64 / 45) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-23 / 64) true))
            (Tree.witness (-61 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-1 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.witness (-133 / 192) true)))
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.witness (-131 / 192) true))))))))

private theorem cover5LLRRRRRRRRRRRRLRLLRLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRRRLRLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRLLRLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLLLLR)

private def cover5LLRRRRRRRRRRRRLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-67 / 96) true)
      (Tree.split
        (Tree.witness (-32 / 23) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (-23 / 64) true)))
            (Tree.witness (-133 / 192) true))
          (Tree.witness (-45 / 64) true))))
    (Tree.witness (-96 / 67) false))

private theorem cover5LLRRRRRRRRRRRRLRLLRLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (13 / 16), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (13 / 16), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 cover5LLRRRRRRRRRRRRLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRLLRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (13 / 16), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLLLR)

private def cover5LLRRRRRRRRRRRRLRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-137 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.witness (-133 / 192) true))
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-45 / 64) true))
              (Tree.witness (192 / 49) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.witness (-67 / 96) true)))
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.witness (-133 / 192) true)))))
        (Tree.witness (4) true))
      (Tree.witness (-65 / 96) true)))

private theorem cover5LLRRRRRRRRRRRRLRLLRLLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRRRLRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRRRLRLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-137 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-67 / 96) true))
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-67 / 96) true)
                        (Tree.witness (-11 / 32) true))
                      (Tree.split
                        (Tree.witness (-133 / 192) true)
                        (Tree.witness (-65 / 192) true))))
                  (Tree.witness (4) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.witness (-133 / 192) true))
              (Tree.split
                (Tree.witness (32 / 21) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-11 / 16) true)
                        (Tree.witness (-65 / 192) true))
                      (Tree.witness (-5 / 16) true)))
                  (Tree.witness (96 / 25) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.witness (-11 / 16) true)))
            (Tree.witness (-96 / 67) false)))
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.witness (-45 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-67 / 96) true))
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-17 / 24) true)))
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-11 / 16) true))
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-45 / 64) true))))
          (Tree.witness (-137 / 192) true))
        (Tree.witness (-23 / 32) true))))

private theorem cover5LLRRRRRRRRRRRRLRLLRLLRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRRRLRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRLLRLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLLRLR)

private def cover5LLRRRRRRRRRRRRLRLLRLLRRTree : Tree :=
  (Tree.witness (-11 / 16) true)

private theorem cover5LLRRRRRRRRRRRRLRLLRLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 cover5LLRRRRRRRRRRRRLRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRLLRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLLRR)


private theorem cover5LLRRRRRRRRRRRRLRLLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLLR)

private def cover5LLRRRRRRRRRRRRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.witness (-43 / 64) true))
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-133 / 192) true)))
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (-17 / 48) true))
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.witness (-67 / 192) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (-17 / 24) true)))
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (-17 / 24) true))))
                (Tree.witness (-137 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.witness (-11 / 32) true)))
                (Tree.witness (-137 / 192) true))
              (Tree.witness (-139 / 192) true)))))
      (Tree.witness (-45 / 64) true))
    (Tree.witness (-23 / 32) true))

private theorem cover5LLRRRRRRRRRRRRLRLLRLR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 cover5LLRRRRRRRRRRRRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRLLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRLR)

private def cover5LLRRRRRRRRRRRRLRLLRRLLTree : Tree :=
  (Tree.witness (-65 / 192) true)

private theorem cover5LLRRRRRRRRRRRRLRLLRRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 2 cover5LLRRRRRRRRRRRRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRRRLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 125) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (-25 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.witness (-67 / 96) true))
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-73 / 192) true))))
          (Tree.witness (4) true)))
      (Tree.witness (-3 / 8) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (96 / 25) true)))
                (Tree.witness (-35 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (192 / 127) false)))
                (Tree.witness (-23 / 64) true))))
          (Tree.witness (192 / 49) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (-133 / 192) true))
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-71 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.split
                      (Tree.witness (3 / 2) false)
                      (Tree.witness (-17 / 24) true)))
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-23 / 64) true))))
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.witness (96 / 25) true))))))
      (Tree.witness (-23 / 64) true)))

private theorem cover5LLRRRRRRRRRRRRLRLLRRLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 3 cover5LLRRRRRRRRRRRRLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRRRLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.witness (-133 / 192) true))
                (Tree.witness (-37 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.witness (-11 / 16) true))
                (Tree.witness (-3 / 8) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-37 / 96) true))
              (Tree.witness (-64 / 45) false)))
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.witness (-67 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.witness (-3 / 8) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-17 / 24) true)))
      (Tree.witness (-71 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.witness (-23 / 64) true))
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.witness (-17 / 48) true)))
            (Tree.witness (-24 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 25) true)
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (96 / 25) true)))
            (Tree.witness (-96 / 67) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (-35 / 96) true))
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (-17 / 48) true)))
            (Tree.witness (-133 / 192) true))
          (Tree.witness (-17 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.witness (48 / 13) true))
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (-37 / 96) true))))))))

private theorem cover5LLRRRRRRRRRRRRLRLLRRLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 3 cover5LLRRRRRRRRRRRRLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRLLRRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRRLRR)


private theorem cover5LLRRRRRRRRRRRRLRLLRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRRLR)

private def cover5LLRRRRRRRRRRRRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-65 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-41 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.witness (-67 / 96) true)))
          (Tree.split
            (Tree.witness (-35 / 96) true)
            (Tree.witness (-137 / 192) true)))
        (Tree.witness (-77 / 192) true))))

private theorem cover5LLRRRRRRRRRRRRLRLLRRRL : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 2 cover5LLRRRRRRRRRRRRLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRRRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (-25 / 64) true))
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (-73 / 192) true)))
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-67 / 96) true))
          (Tree.witness (-45 / 64) true))
        (Tree.witness (-73 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (-71 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (-137 / 192) true))
                    (Tree.witness (-137 / 192) true))
                  (Tree.witness (-23 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-35 / 96) true))
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-17 / 48) true))))
            (Tree.split
              (Tree.witness (64 / 17) true)
              (Tree.witness (-139 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.witness (-67 / 192) true)))
              (Tree.witness (-139 / 192) true))
            (Tree.witness (-35 / 48) true)))
        (Tree.split
          (Tree.witness (-67 / 192) true)
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.witness (-133 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-37 / 96) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-137 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-25 / 64) true)))
              (Tree.witness (-137 / 192) true)))
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.witness (-139 / 192) true))))))

private theorem cover5LLRRRRRRRRRRRRLRLLRRRR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 2 cover5LLRRRRRRRRRRRRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRLLRRR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRRRR)


private theorem cover5LLRRRRRRRRRRRRLRLLRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRRR)


private theorem cover5LLRRRRRRRRRRRRLRLLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLRR)


private theorem cover5LLRRRRRRRRRRRRLRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (7 / 8), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLLR)

private def cover5LLRRRRRRRRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-35 / 64) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 23) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.witness (-27 / 64) true))
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.witness (-19 / 48) true)))
            (Tree.witness (-24 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.split
                      (Tree.witness (64 / 17) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-125 / 192) true)))
              (Tree.split
                (Tree.witness (-192 / 133) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 192) true)
                    (Tree.split
                      (Tree.witness (3 / 2) false)
                      (Tree.witness (-64 / 45) false)))
                  (Tree.split
                    (Tree.witness (-3 / 8) true)
                    (Tree.witness (-133 / 192) true)))))
            (Tree.witness (-192 / 133) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-43 / 96) true))
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (-13 / 32) true)))
            (Tree.witness (-2 / 3) true))
          (Tree.witness (-67 / 96) true)))))

private theorem cover5LLRRRRRRRRRRRRLRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 cover5LLRRRRRRRRRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRLR)

private def cover5LLRRRRRRRRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 24) true)
        (Tree.witness (96 / 25) true))
      (Tree.split
        (Tree.witness (-137 / 192) true)
        (Tree.split
          (Tree.witness (64 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 17) true)
              (Tree.witness (-23 / 32) true))
            (Tree.witness (-35 / 48) true)))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.split
                    (Tree.witness (48 / 13) true)
                    (Tree.witness (-139 / 192) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-47 / 64) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRRRRRRLRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 cover5LLRRRRRRRRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLRR)


private theorem cover5LLRRRRRRRRRRRRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRRRRRRLR)

private def cover5LLRRRRRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.split
          (Tree.witness (-79 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.witness (-3 / 8) true))
            (Tree.witness (-41 / 96) true))))
      (Tree.witness (192 / 53) true))
    (Tree.split
      (Tree.witness (-19 / 48) true)
      (Tree.split
        (Tree.witness (64 / 17) true)
        (Tree.split
          (Tree.witness (-109 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 17) true)
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-5 / 12) true))))
                (Tree.witness (192 / 49) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-83 / 192) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (64 / 43) false))))))

private theorem cover5LLRRRRRRRRRRRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 cover5LLRRRRRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRRRRRRR)


private theorem cover5LLRRRRRRRRRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRRRRRR)

public theorem cover5LLRRRRRRRRRRR_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := cover5LLRRRRRRRRRRR

end CFM.Six.PhaseCover
