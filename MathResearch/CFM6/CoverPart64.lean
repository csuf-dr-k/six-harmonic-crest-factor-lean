module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLRLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 192) false)
                  (Tree.witness (-19 / 48) true))
                (Tree.witness (-79 / 192) true))))
          (Tree.witness (-7 / 192) false)))
      (Tree.witness (-37 / 96) true)))

private theorem cover2RRLRLLLLLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RRLRLLLLLLLLTree (by decide +kernel)

private def cover2RRLRLLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-17 / 48) true))
              (Tree.witness (-73 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.witness (63 / 64) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (-71 / 192) true))))
        (Tree.witness (-1 / 64) false)))
    (Tree.witness (-67 / 192) true))

private theorem cover2RRLRLLLLLLLRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover2RRLRLLLLLLLRLTree (by decide +kernel)

private def cover2RRLRLLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 192) false)
            (Tree.split
              (Tree.witness (-63 / 64) true)
              (Tree.witness (-1 / 48) false)))
          (Tree.witness (-95 / 96) true))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (0) false)
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (-1 / 96) false)))
              (Tree.witness (-25 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (-31 / 32) true))
                    (Tree.witness (-191 / 192) true))
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-63 / 64) true)
                          (Tree.witness (-3 / 8) true))
                        (Tree.witness (-25 / 64) true))
                      (Tree.witness (-32 / 17) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-73 / 192) true)
                      (Tree.witness (-23 / 24) true))
                    (Tree.witness (-1) true))))
              (Tree.witness (-67 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-23 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (63 / 64) false))
                        (Tree.witness (-73 / 192) true)))
                    (Tree.witness (61 / 64) false))
                  (Tree.witness (-1) true)))
              (Tree.split
                (Tree.witness (-1 / 64) false)
                (Tree.witness (-3 / 8) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (-73 / 192) true)))
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true)))
              (Tree.split
                (Tree.witness (-63 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 8) true)
                    (Tree.split
                      (Tree.witness (-35 / 96) true)
                      (Tree.witness (-1) true)))
                  (Tree.witness (-1) true))))))
        (Tree.split
          (Tree.witness (-1 / 48) false)
          (Tree.witness (-1) true))))
    (Tree.witness (-1 / 32) false))

private theorem cover2RRLRLLLLLLLRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover2RRLRLLLLLLLRRTree (by decide +kernel)


private theorem cover2RRLRLLLLLLLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLLLLLLLRL) (hr.symm ▸ cover2RRLRLLLLLLLRR)


private theorem cover2RRLRLLLLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLLLLLLL) (hr.symm ▸ cover2RRLRLLLLLLLR)

private def cover2RRLRLLLLLLRTree : Tree :=
  (Tree.witness (-1 / 32) false)

private theorem cover2RRLRLLLLLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2RRLRLLLLLLRTree (by decide +kernel)


private theorem cover2RRLRLLLLLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLLLLLL) (hr.symm ▸ cover2RRLRLLLLLLR)

private def cover2RRLRLLLLLRLLTree : Tree :=
  (Tree.witness (-27 / 64) true)

private theorem cover2RRLRLLLLLRLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2RRLRLLLLLRLLTree (by decide +kernel)

private def cover2RRLRLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.split
              (Tree.witness (192 / 167) false)
              (Tree.witness (-5 / 12) true))))
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-25 / 64) true))
              (Tree.witness (-13 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 63) true)
                (Tree.witness (64 / 55) false))
              (Tree.witness (-77 / 192) true)))))
      (Tree.witness (-83 / 192) true))
    (Tree.witness (-83 / 192) true))

private theorem cover2RRLRLLLLLRLRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2RRLRLLLLLRLRLTree (by decide +kernel)

private def cover2RRLRLLLLLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-13 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (-64 / 33) false)))
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-77 / 192) true)
                      (Tree.witness (-1) true)))
                  (Tree.witness (-13 / 32) true)))))
          (Tree.witness (-83 / 192) true))
        (Tree.witness (-41 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.witness (48 / 43) false)
                  (Tree.witness (-13 / 32) true)))
              (Tree.witness (191 / 192) false)))
          (Tree.witness (187 / 192) false))
        (Tree.witness (-13 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (95 / 96) false)
                (Tree.split
                  (Tree.witness (-192 / 97) false)
                  (Tree.split
                    (Tree.witness (-192 / 97) false)
                    (Tree.witness (-13 / 32) true))))
              (Tree.witness (185 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (192 / 169) false))
                  (Tree.witness (-25 / 64) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.witness (96 / 89) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.witness (-96 / 95) true))))
          (Tree.witness (-27 / 64) true)))))

private theorem cover2RRLRLLLLLRLRRLLL : Exterior true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLRLLLLLRLRRLLLTree (by decide +kernel)

private def cover2RRLRLLLLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 96) false)
          (Tree.witness (-83 / 192) true))
        (Tree.witness (-83 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-79 / 192) true))
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (-5 / 12) true)
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-7 / 16) true))
                  (Tree.witness (-83 / 192) true))))))
        (Tree.witness (-79 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (96 / 85) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 191) true)
                  (Tree.witness (-27 / 64) true)))
              (Tree.witness (-1) true))))
        (Tree.witness (-3 / 8) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (8 / 7) false)
                  (Tree.witness (-41 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (96 / 83) false))
                  (Tree.witness (-13 / 32) true)))
              (Tree.split
                (Tree.witness (192 / 173) false)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.witness (-5 / 192) false)
          (Tree.split
            (Tree.witness (-13 / 32) true)
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.witness (-1) true)))))))

private theorem cover2RRLRLLLLLRLRRLLR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLRLLLLLRLRRLLRTree (by decide +kernel)


private theorem cover2RRLRLLLLLRLRRLL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLLLLRLRRLLL) (hr.symm ▸ cover2RRLRLLLLLRLRRLLR)

private def cover2RRLRLLLLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-23 / 48) true)
      (Tree.witness (61 / 64) false))
    (Tree.split
      (Tree.witness (-23 / 48) true)
      (Tree.split
        (Tree.witness (16 / 15) false)
        (Tree.split
          (Tree.witness (192 / 173) false)
          (Tree.witness (-43 / 96) true)))))

private theorem cover2RRLRLLLLLRLRRLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 cover2RRLRLLLLLRLRRLRTree (by decide +kernel)


private theorem cover2RRLRLLLLLRLRRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLLLLRLRRLL) (hr.symm ▸ cover2RRLRLLLLLRLRRLR)

private def cover2RRLRLLLLLRLRRRTree : Tree :=
  (Tree.witness (-79 / 192) true)

private theorem cover2RRLRLLLLLRLRRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover2RRLRLLLLLRLRRRTree (by decide +kernel)


private theorem cover2RRLRLLLLLRLRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLLLLRLRRL) (hr.symm ▸ cover2RRLRLLLLLRLRRR)


private theorem cover2RRLRLLLLLRLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLLLLLRLRL) (hr.symm ▸ cover2RRLRLLLLLRLRR)


private theorem cover2RRLRLLLLLRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLLLLRLL) (hr.symm ▸ cover2RRLRLLLLLRLR)

private def cover2RRLRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 24) false)
        (Tree.witness (-89 / 192) true))
      (Tree.witness (-29 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 24) false)
        (Tree.witness (-91 / 192) true))
      (Tree.witness (-85 / 192) true)))

private theorem cover2RRLRLLLLLRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2RRLRLLLLLRRLTree (by decide +kernel)

private def cover2RRLRLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 32) false)
          (Tree.witness (-192 / 187) true))
        (Tree.witness (-3 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.witness (8 / 7) false)
            (Tree.split
              (Tree.witness (6 / 5) false)
              (Tree.witness (-85 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 24) false)
                (Tree.witness (-11 / 24) true))
              (Tree.witness (-29 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 64) false)
                (Tree.witness (-15 / 32) true))
              (Tree.witness (-29 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 79) false)
              (Tree.witness (-19 / 48) true))
            (Tree.split
              (Tree.witness (192 / 167) false)
              (Tree.split
                (Tree.witness (-1 / 16) false)
                (Tree.witness (-43 / 96) true)))))))
    (Tree.witness (-73 / 192) true))

private theorem cover2RRLRLLLLLRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2RRLRLLLLLRRRLTree (by decide +kernel)

private def cover2RRLRLLLLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.witness (-13 / 192) false)))
      (Tree.witness (-64 / 63) true))
    (Tree.witness (-11 / 192) false))

private theorem cover2RRLRLLLLLRRRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover2RRLRLLLLLRRRRLLTree (by decide +kernel)

private def cover2RRLRLLLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-31 / 64) true))
                    (Tree.witness (-89 / 192) true)))))
            (Tree.witness (-33 / 64) true))
          (Tree.witness (-23 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 173) false)
          (Tree.witness (-83 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 29) false)
                  (Tree.split
                    (Tree.witness (192 / 175) false)
                    (Tree.witness (-7 / 16) true)))
                (Tree.split
                  (Tree.witness (8 / 7) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (-192 / 191) true))
            (Tree.witness (192 / 167) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.witness (-11 / 192) false))
            (Tree.witness (-23 / 48) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 96) false)
            (Tree.witness (-23 / 48) true))
          (Tree.witness (-29 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 64) false)
            (Tree.witness (-23 / 48) true))
          (Tree.witness (-41 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (32 / 27) false))
          (Tree.split
            (Tree.witness (-13 / 192) false)
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.witness (-1 / 16) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (64 / 57) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 167) false)
                  (Tree.split
                    (Tree.witness (192 / 167) false)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-1 / 2) true))))
                (Tree.witness (-192 / 191) true))))
          (Tree.split
            (Tree.witness (-7 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 192) true)
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.witness (-192 / 179) true)))
              (Tree.witness (-13 / 192) false)))))))

private theorem cover2RRLRLLLLLRRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 cover2RRLRLLLLLRRRRLRTree (by decide +kernel)


private theorem cover2RRLRLLLLLRRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLLLLRRRRLL) (hr.symm ▸ cover2RRLRLLLLLRRRRLR)

private def cover2RRLRLLLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-7 / 96) false)
    (Tree.witness (-27 / 64) true))

private theorem cover2RRLRLLLLLRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover2RRLRLLLLLRRRRRTree (by decide +kernel)


private theorem cover2RRLRLLLLLRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLLLLRRRRL) (hr.symm ▸ cover2RRLRLLLLLRRRRR)


private theorem cover2RRLRLLLLLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLLLLLRRRL) (hr.symm ▸ cover2RRLRLLLLLRRRR)


private theorem cover2RRLRLLLLLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLLLLRRL) (hr.symm ▸ cover2RRLRLLLLLRRR)


private theorem cover2RRLRLLLLLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLLLLRL) (hr.symm ▸ cover2RRLRLLLLLRR)


private theorem cover2RRLRLLLLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLLLLL) (hr.symm ▸ cover2RRLRLLLLLR)

private def cover2RRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 96) false)
    (Tree.witness (-85 / 192) true))

private theorem cover2RRLRLLLLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2RRLRLLLLRTree (by decide +kernel)


private theorem cover2RRLRLLLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLLLL) (hr.symm ▸ cover2RRLRLLLLR)

public theorem cover2RRLRLLLL_checked : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := cover2RRLRLLLL
private def cover5LLRRRRRLRLRLRLLLLRLRRRRRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLLTree : Tree :=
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
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLRRTree : Tree :=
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
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 18699419) true)))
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 96) true)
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
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true)))))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-25 / 96) true)))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (15679283 / 100000000) false))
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
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRRRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRRR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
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
                                          (Tree.witness (-50000000 / 18699419) true)
                                          (Tree.split
                                            (Tree.witness (-50000000 / 18699419) true)
                                            (Tree.witness (25000000 / 5300587) true)))
                                        (Tree.witness (25000000 / 5300587) true)))
                                    (Tree.witness (-50000000 / 18699419) true))))
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-50000000 / 18699419) true)
                                (Tree.split
                                  (Tree.witness (-50000000 / 18699419) true)
                                  (Tree.split
                                    (Tree.split
                                      (Tree.split
                                        (Tree.witness (-50000000 / 18699419) true)
                                        (Tree.witness (-1638027 / 6250000) true))
                                      (Tree.witness (-50000000 / 18699419) true))
                                    (Tree.witness (-50000000 / 18699419) true))))
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.witness (-50000000 / 18699419) true))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-50000000 / 18699419) true)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (-50000000 / 18699419) true))
                          (Tree.witness (-50000000 / 18699419) true))))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))))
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
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (15679283 / 100000000) false)))))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLLRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLRTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRLLTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 18699419) true))))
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (9 / 16), (289 / 512), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (9 / 16), (289 / 512), (1 / 4), (65 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRLRTree : Tree :=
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true)))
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
                    (Tree.witness (-60607241 / 100000000) true))))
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
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-8 / 3) true)))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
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
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (9 / 16), (289 / 512), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (289 / 512), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (261 / 512), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (261 / 512), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (261 / 512), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (261 / 512), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-201 / 512), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-201 / 512), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLRTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-8 / 3) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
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
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-50000000 / 18699419) true))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 18699419) true))))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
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
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (15679283 / 100000000) false))))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              Tree.localLeaf)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              Tree.localLeaf))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRLRTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true))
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
                      (Tree.witness (-60607241 / 100000000) true)))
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
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (145 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (145 / 256), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (131 / 256), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 64) true)
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-29 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-60607241 / 100000000) true)))))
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-101 / 256), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRRTree : Tree :=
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 18699419) true))))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 18699419) true)))))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLL
private def cover5LLRRRRRRRLRLLRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 96) false)
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.witness (11 / 96) false)))
      (Tree.witness (11 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-17 / 48) true))
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (-11 / 32) true)))
              (Tree.witness (-2 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-65 / 96) true))))
      (Tree.split
        (Tree.witness (-2 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.witness (-1 / 3) true))
                (Tree.witness (7 / 64) false))
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (-31 / 96) true)))))
          (Tree.witness (5 / 48) false)))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRRL : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 192) true)
                      (Tree.witness (-65 / 96) true))
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (-65 / 192) true))
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-21 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1 / 3) true))
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (-31 / 96) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (-65 / 96) true))
                    (Tree.witness (-65 / 96) true)))
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 192) true)
                      (Tree.witness (-43 / 64) true))
                    (Tree.witness (-43 / 64) true))))
              (Tree.witness (-11 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-133 / 192) true))))
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (-65 / 96) true)))
          (Tree.witness (3 / 32) false))))
    (Tree.split
      (Tree.witness (-65 / 96) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.witness (7 / 64) false))
              (Tree.witness (-67 / 96) true))
            (Tree.witness (-45 / 64) true))
          (Tree.witness (-45 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLRRRRRLRRR : Exterior false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRLRR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRLRRR)

public theorem cover5LLRRRRRRRLRLLRRRRRLRR_checked : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRRRRLRR
private def cover5RLRRRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 192) false)
              (Tree.witness (-64 / 3) false))
            (Tree.witness (5 / 96) false))
          (Tree.witness (1 / 24) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.split
                  (Tree.witness (1 / 16) false)
                  (Tree.witness (-7 / 16) true)))
              (Tree.witness (-27 / 64) true)))
          (Tree.split
            (Tree.witness (-64 / 3) false)
            (Tree.witness (1 / 24) false))))
      (Tree.split
        (Tree.witness (11 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.witness (-48) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 96) false)
                  (Tree.witness (-73 / 192) true))
                (Tree.witness (11 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 96) false)
                  (Tree.witness (-41 / 96) true))
                (Tree.witness (11 / 192) false))))
          (Tree.witness (11 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (3 / 64) false))
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.witness (-32) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 5) false)
            (Tree.witness (5 / 96) false))
          (Tree.witness (1 / 24) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48) false)
                  (Tree.witness (-31 / 64) true))
                (Tree.split
                  (Tree.witness (3 / 64) false)
                  (Tree.witness (-77 / 192) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-96) false))))
          (Tree.witness (-32) false)))))

private theorem cover5RLRRRLRRRRRL : Exterior false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover5RLRRRLRRRRRLTree (by decide +kernel)

private def cover5RLRRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.split
                  (Tree.witness (3 / 64) false)
                  (Tree.witness (48 / 29) false)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (7 / 192) false)
                  (Tree.witness (-13 / 24) true))))
            (Tree.split
              (Tree.witness (32 / 19) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (1 / 48) false)))
      (Tree.split
        (Tree.witness (7 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.split
              (Tree.witness (96 / 61) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 96) true)
                  (Tree.witness (96 / 61) false))
                (Tree.witness (7 / 192) false))))
          (Tree.witness (5 / 192) false))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-145 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (7 / 192) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (1 / 96) false)))))

private theorem cover5RLRRRLRRRRRR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover5RLRRRLRRRRRRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRRRRRL) (hr.symm ▸ cover5RLRRRLRRRRRR)

public theorem cover5RLRRRLRRRRR_checked : Exterior false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := cover5RLRRRLRRRRR
private def cover7LLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-15 / 64) true)
          (Tree.split
            (Tree.witness (-47 / 192) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 48) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-11 / 48) true))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-49 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 71) true)
                (Tree.witness (-23 / 96) true))
              (Tree.witness (-192 / 71) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-96 / 35) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (15679283 / 100000000) false))))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-13 / 64) true)))

private theorem cover7LLRLRRL : Exterior false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover7LLRLRRLTree (by decide +kernel)

public theorem cover7LLRLRRL_checked : Exterior false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover7LLRLRRL
private def cover7LLRLRRRRLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.split
            (Tree.witness (-24 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.split
                    (Tree.witness (-192 / 137) false)
                    (Tree.split
                      (Tree.witness (-64 / 45) false)
                      (Tree.split
                        (Tree.witness (3 / 2) false)
                        (Tree.witness (-192 / 137) false)))))
                (Tree.witness (-96 / 67) false))
              (Tree.witness (-192 / 139) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.witness (192 / 127) false))
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 125) false)
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (32 / 21) false)))
                  (Tree.witness (-65 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.witness (32 / 21) false))
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.witness (192 / 131) false)))))))
      (Tree.split
        (Tree.witness (-96 / 67) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (3 / 2) false)
              (Tree.witness (-24 / 17) false)))
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 133) false)
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (16 / 11) false)))
                  (Tree.witness (-65 / 192) true))
                (Tree.witness (-59 / 192) true))
              (Tree.witness (-16 / 11) false))))))
    (Tree.witness (-24 / 17) false))

private theorem cover7LLRLRRRRLRRRRLLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 45) false)
            (Tree.witness (4) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 133) false)
                  (Tree.witness (4) true))
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.split
                    (Tree.witness (-192 / 133) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 49) true)
                        (Tree.witness (-24 / 17) false))
                      (Tree.witness (4) true)))))
              (Tree.witness (-24 / 17) false))
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.witness (-71 / 96) true))))
        (Tree.witness (192 / 131) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 131) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.split
                    (Tree.witness (-96 / 67) false)
                    (Tree.split
                      (Tree.witness (-16 / 11) false)
                      (Tree.split
                        (Tree.witness (192 / 49) true)
                        (Tree.witness (-96 / 67) false)))))
                (Tree.witness (-96 / 65) false))
              (Tree.witness (-24 / 17) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.split
                  (Tree.witness (-3 / 4) true)
                  (Tree.witness (48 / 13) true)))
              (Tree.witness (-192 / 133) false))))
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 133) false)
                  (Tree.witness (192 / 127) false))
                (Tree.witness (-64 / 43) false)))
            (Tree.witness (192 / 131) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 137) false)
        (Tree.split
          (Tree.witness (-96 / 67) false)
          (Tree.split
            (Tree.witness (-192 / 133) false)
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.witness (-96 / 67) false)))))
      (Tree.witness (-192 / 131) false)))

private theorem cover7LLRLRRRRLRRRRLLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLLR)

public theorem cover7LLRLRRRRLRRRRLLL_checked : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRRLLL
private def cover7RLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.witness (11 / 192) false))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (19 / 192) false))
    (Tree.witness (13 / 192) false))

private theorem cover7RLRR : Exterior false false false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) :=
  check_sound false false false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 cover7RLRRTree (by decide +kernel)

public theorem cover7RLRR_checked : Exterior false false false (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover7RLRR

end CFM.Six.PhaseCover
