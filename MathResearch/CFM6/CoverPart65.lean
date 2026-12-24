module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 192) false)
              (Tree.witness (-12 / 7) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.witness (-1 / 48) false))
              (Tree.witness (-23 / 24) true)))
          (Tree.witness (0) false))
        (Tree.split
          (Tree.witness (-192 / 101) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 192) false)
              (Tree.witness (-24 / 13) false))
            (Tree.split
              (Tree.witness (-1 / 64) false)
              (Tree.witness (-187 / 192) true)))))
      (Tree.witness (-5 / 192) false))
    (Tree.split
      (Tree.witness (-16 / 9) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 13) false)
          (Tree.witness (-1 / 192) false))
        (Tree.split
          (Tree.witness (-24 / 13) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 24) false)
              (Tree.witness (-96 / 53) false))
            (Tree.witness (-192 / 97) false))))))

private theorem cover2RRLRLLLRLLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RRLRLLLRLLLLTree (by decide +kernel)

private def cover2RRLRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-63 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 103) false)
                (Tree.split
                  (Tree.witness (-1 / 192) false)
                  (Tree.split
                    (Tree.witness (-192 / 101) false)
                    (Tree.witness (-1 / 48) false))))
              (Tree.witness (-64 / 35) false))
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
                          (Tree.witness (-37 / 96) true))
                        (Tree.witness (-1) true))
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))))
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 48) false)
            (Tree.split
              (Tree.witness (-1 / 48) false)
              (Tree.witness (-1) true)))
          (Tree.witness (-1 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.witness (-48 / 25) false)
                (Tree.witness (-73 / 192) true)))
            (Tree.split
              (Tree.witness (-1 / 64) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-7 / 192) false))))
          (Tree.witness (-1 / 24) false))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-192 / 95) false)
          (Tree.witness (-1) true)))))

private theorem cover2RRLRLLLRLLLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RRLRLLLRLLLRTree (by decide +kernel)


private theorem cover2RRLRLLLRLLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLLRLLLL) (hr.symm ▸ cover2RRLRLLLRLLLR)

private def cover2RRLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 192) false)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (-1 / 32) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (-5 / 96) false))
      (Tree.witness (-1) true)))

private theorem cover2RRLRLLLRLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2RRLRLLLRLLRTree (by decide +kernel)


private theorem cover2RRLRLLLRLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLLRLLL) (hr.symm ▸ cover2RRLRLLLRLLR)

private def cover2RRLRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.witness (-2) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (-2) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 25) false)
                    (Tree.witness (-5 / 192) false))
                  (Tree.witness (-85 / 192) true))
                (Tree.witness (-83 / 192) true))
              (Tree.witness (-96 / 49) false))))
        (Tree.witness (-47 / 96) true))
      (Tree.witness (-85 / 192) true))
    (Tree.split
      (Tree.witness (-96 / 47) false)
      (Tree.split
        (Tree.witness (-96 / 47) false)
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.witness (-47 / 96) true)
            (Tree.witness (-192 / 89) false))))))

private theorem cover2RRLRLLLRLRLL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2RRLRLLLRLRLLTree (by decide +kernel)

private def cover2RRLRLLLRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 31) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 49) false)
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 97) false)
              (Tree.witness (31 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-95 / 96) true)
                    (Tree.witness (191 / 192) false))
                  (Tree.witness (-96 / 47) false))
                (Tree.witness (-64 / 33) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (191 / 192) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (23 / 24) false)))
                (Tree.witness (-1) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-2) false)
                  (Tree.witness (-19 / 48) true))
                (Tree.witness (-96 / 49) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-5 / 12) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.witness (-2) false)))
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-41 / 96) true))
                  (Tree.witness (-83 / 192) true))
                (Tree.witness (-96 / 47) false))))))
      (Tree.witness (-192 / 97) false)))

private theorem cover2RRLRLLLRLRLRLLLL : Exterior true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLRLLLRLRLRLLLLTree (by decide +kernel)

private def cover2RRLRLLLRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-191 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (-64 / 33) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-41 / 96) true))
                  (Tree.witness (-41 / 96) true))
                (Tree.witness (-96 / 49) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-89 / 192) true))
                  (Tree.witness (-29 / 64) true))
                (Tree.witness (-2) false))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.witness (-7 / 192) false)
          (Tree.witness (-5 / 12) true)))
      (Tree.witness (-2) false))
    (Tree.split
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
                    (Tree.split
                      (Tree.witness (-27 / 64) true)
                      (Tree.witness (-1) true))))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.witness (-64 / 31) false))
              (Tree.witness (-48 / 47) true))
            (Tree.witness (-1) true))))
      (Tree.witness (-1) true)))

private theorem cover2RRLRLLLRLRLRLLLR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover2RRLRLLLRLRLRLLLRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRLRLLL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLLRLRLRLLLL) (hr.symm ▸ cover2RRLRLLLRLRLRLLLR)

private def cover2RRLRLLLRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 24) true)
      (Tree.witness (-48 / 23) false))
    (Tree.split
      (Tree.split
        (Tree.witness (95 / 96) false)
        (Tree.witness (-83 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-2) false)
          (Tree.witness (187 / 192) false))
        (Tree.witness (-32 / 15) false))))

private theorem cover2RRLRLLLRLRLRLLRL : Exterior true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover2RRLRLLLRLRLRLLRLTree (by decide +kernel)

private def cover2RRLRLLLRLRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-1 / 2) true))
                (Tree.witness (-15 / 32) true)))))
        (Tree.witness (-103 / 192) true))
      (Tree.witness (-31 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 47) false)
        (Tree.witness (-25 / 48) true))
      (Tree.split
        (Tree.witness (-48 / 23) false)
        (Tree.witness (-101 / 192) true))))

private theorem cover2RRLRLLLRLRLRLLRRL : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 cover2RRLRLLLRLRLRLLRRLTree (by decide +kernel)

private def cover2RRLRLLLRLRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 173) false)
            (Tree.split
              (Tree.witness (64 / 59) false)
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.witness (-23 / 48) true))))
          (Tree.witness (16 / 15) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-11 / 24) true))
              (Tree.witness (-7 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (192 / 173) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-89 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 169) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (47 / 48) false)))
            (Tree.witness (-1) true))))
      (Tree.witness (191 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 23) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-11 / 24) true))
              (Tree.witness (-29 / 64) true))))
        (Tree.split
          (Tree.witness (-43 / 96) true)
          (Tree.split
            (Tree.witness (-41 / 96) true)
            (Tree.split
              (Tree.witness (-96 / 95) true)
              (Tree.witness (-85 / 192) true)))))
      (Tree.witness (-47 / 96) true)))

private theorem cover2RRLRLLLRLRLRLLRRRL : Exterior true false true (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover2RRLRLLLRLRLRLLRRRLTree (by decide +kernel)

private def cover2RRLRLLLRLRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 31) false)
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (-96 / 47) false))
          (Tree.witness (95 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 43) false)
              (Tree.witness (-1 / 2) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-35 / 64) true))
              (Tree.witness (-32 / 15) false)))
          (Tree.split
            (Tree.witness (1) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (63 / 64) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (63 / 64) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 23) false)
        (Tree.split
          (Tree.witness (-32 / 15) false)
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 2) true)
          (Tree.split
            (Tree.witness (-23 / 48) true)
            (Tree.witness (-192 / 91) false)))
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-33 / 64) true))
              (Tree.witness (-47 / 96) true))
            (Tree.witness (-192 / 89) false))))))

private theorem cover2RRLRLLLRLRLRLLRRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover2RRLRLLLRLRLRLLRRRRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRLRLLRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLLLRLRLRLLRRRL) (hr.symm ▸ cover2RRLRLLLRLRLRLLRRRR)


private theorem cover2RRLRLLLRLRLRLLRR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLLRLRLRLLRRL) (hr.symm ▸ cover2RRLRLLLRLRLRLLRRR)


private theorem cover2RRLRLLLRLRLRLLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLLRLRLRLLRL) (hr.symm ▸ cover2RRLRLLLRLRLRLLRR)


private theorem cover2RRLRLLLRLRLRLL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLLRLRLRLLL) (hr.symm ▸ cover2RRLRLLLRLRLRLLR)

private def cover2RRLRLLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-77 / 192) true)
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.witness (-96 / 47) false)
            (Tree.witness (-13 / 32) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 192) false)
              (Tree.witness (-83 / 192) true))
            (Tree.witness (-7 / 16) true)))
        (Tree.split
          (Tree.witness (-1 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-192 / 91) false)
                (Tree.witness (-1) true)))
            (Tree.witness (-13 / 192) false)))))
    (Tree.split
      (Tree.witness (-43 / 96) true)
      (Tree.split
        (Tree.witness (-47 / 96) true)
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.split
                    (Tree.witness (-29 / 64) true)
                    (Tree.witness (-64 / 63) true))))
              (Tree.witness (-95 / 192) true))
            (Tree.witness (-23 / 48) true))))))

private theorem cover2RRLRLLLRLRLRLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover2RRLRLLLRLRLRLRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRLRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLLRLRLRLL) (hr.symm ▸ cover2RRLRLLLRLRLRLR)

private def cover2RRLRLLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 23) false)
    (Tree.split
      (Tree.witness (-48 / 23) false)
      (Tree.witness (-24 / 11) false)))

private theorem cover2RRLRLLLRLRLRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2RRLRLLLRLRLRRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLLLRLRLRL) (hr.symm ▸ cover2RRLRLLLRLRLRR)


private theorem cover2RRLRLLLRLRL : Exterior true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLLRLRLL) (hr.symm ▸ cover2RRLRLLLRLRLR)

private def cover2RRLRLLLRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 192) false)
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (-1) true)))))
          (Tree.witness (-3 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-191 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 32) true)
                (Tree.split
                  (Tree.witness (-43 / 96) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-29 / 64) true))))
              (Tree.witness (-5 / 96) false)))
          (Tree.witness (-13 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-96 / 49) false)
              (Tree.witness (-1) true)))
          (Tree.witness (-11 / 192) false))))
    (Tree.witness (-3 / 64) false))

private theorem cover2RRLRLLLRLRRLLLL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover2RRLRLLLRLRRLLLLTree (by decide +kernel)

private def cover2RRLRLLLRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-25 / 48) true)
      (Tree.split
        (Tree.witness (-1 / 2) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.witness (-192 / 97) false)))
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (-1) true))))
            (Tree.witness (-9 / 16) true))
          (Tree.witness (-31 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-33 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.split
                    (Tree.witness (-31 / 32) true)
                    (Tree.witness (-95 / 192) true)))))
            (Tree.witness (-109 / 192) true))
          (Tree.witness (-97 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 64) false)
            (Tree.witness (-13 / 24) true))
          (Tree.witness (-31 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 2) true)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 16) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true)))
            (Tree.witness (-13 / 24) true))
          (Tree.split
            (Tree.witness (-7 / 96) false)
            (Tree.witness (-103 / 192) true))))))

private theorem cover2RRLRLLLRLRRLLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 cover2RRLRLLLRLRRLLLRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRRLLL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLLRLRRLLLL) (hr.symm ▸ cover2RRLRLLLRLRRLLLR)

private def cover2RRLRLLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-7 / 96) false)
    (Tree.witness (-47 / 96) true))

private theorem cover2RRLRLLLRLRRLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover2RRLRLLLRLRRLLRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLLRLRRLLL) (hr.symm ▸ cover2RRLRLLLRLRRLLR)

private def cover2RRLRLLLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-11 / 192) false))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2) false)
              (Tree.witness (-7 / 12) true))
            (Tree.witness (-47 / 96) true))
          (Tree.witness (-2) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 49) false)
              (Tree.witness (-17 / 32) true))
            (Tree.split
              (Tree.witness (-192 / 95) false)
              (Tree.witness (-103 / 192) true)))
          (Tree.witness (-192 / 97) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-33 / 64) true)
                    (Tree.witness (-96 / 49) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-47 / 96) true))
                    (Tree.witness (-1) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (8) false)
                      (Tree.witness (-47 / 96) true))
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true)))
              (Tree.witness (-107 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.witness (-3 / 64) false))
              (Tree.witness (-53 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-192 / 95) false)
                (Tree.split
                  (Tree.witness (-32 / 5) true)
                  (Tree.witness (-1) true))))
            (Tree.split
              (Tree.witness (-192 / 95) false)
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.split
                  (Tree.witness (-64 / 9) true)
                  (Tree.witness (-32 / 15) false))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.split
                    (Tree.witness (-13 / 24) true)
                    (Tree.witness (-1) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 96) true)
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true))))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.split
                    (Tree.witness (-33 / 64) true)
                    (Tree.witness (-1) true))))))
          (Tree.witness (-48 / 23) false)))))

private theorem cover2RRLRLLLRLRRLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover2RRLRLLLRLRRLRLTree (by decide +kernel)

private def cover2RRLRLLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 192) false)
          (Tree.witness (-192 / 97) false))
        (Tree.split
          (Tree.witness (-13 / 192) false)
          (Tree.witness (-96 / 49) false)))
      (Tree.witness (-11 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 24) true)
        (Tree.split
          (Tree.witness (-91 / 192) true)
          (Tree.witness (-192 / 91) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 95) false)
                (Tree.witness (-11 / 192) false))
              (Tree.witness (-97 / 192) true))
            (Tree.witness (-23 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 12) false)
              (Tree.witness (-33 / 64) true))
            (Tree.witness (-47 / 96) true))
          (Tree.split
            (Tree.witness (-192 / 89) false)
            (Tree.witness (-7 / 96) false))))))

private theorem cover2RRLRLLLRLRRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover2RRLRLLLRLRRLRRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLLRLRRLRL) (hr.symm ▸ cover2RRLRLLLRLRRLRR)


private theorem cover2RRLRLLLRLRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLLLRLRRLL) (hr.symm ▸ cover2RRLRLLLRLRRLR)

private def cover2RRLRLLLRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (-1 / 16) false))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true))
    (Tree.witness (-1) true))

private theorem cover2RRLRLLLRLRRRLLL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover2RRLRLLLRLRRRLLLTree (by decide +kernel)

private def cover2RRLRLLLRLRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-1 / 2) true))
                (Tree.witness (-15 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-23 / 48) true))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-95 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.split
                (Tree.witness (-47 / 48) true)
                (Tree.witness (-91 / 192) true)))
            (Tree.witness (-1) true)))
        (Tree.witness (-25 / 48) true))
      (Tree.witness (-29 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-33 / 64) true))
                (Tree.witness (-15 / 32) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-107 / 192) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.witness (-97 / 192) true))))

private theorem cover2RRLRLLLRLRRRLLRLL : Exterior true false true (⟨(1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 cover2RRLRLLLRLRRRLLRLLTree (by decide +kernel)

private def cover2RRLRLLLRLRRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 63) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.witness (192 / 173) false))
        (Tree.split
          (Tree.split
            (Tree.witness (12 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-103 / 192) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-103 / 192) true))))
          (Tree.split
            (Tree.witness (96 / 85) false)
            (Tree.witness (-48 / 47) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.witness (-192 / 187) true))
          (Tree.witness (-96 / 95) true))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.witness (-91 / 192) true)
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-1 / 2) true))
              (Tree.witness (-23 / 48) true)))))))

private theorem cover2RRLRLLLRLRRRLLRLRL : Exterior true false true (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 2), (-3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 2), (-3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover2RRLRLLLRLRRRLLRLRLTree (by decide +kernel)

private def cover2RRLRLLLRLRRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-35 / 64) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-13 / 24) true)))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-17 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (12 / 11) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (95 / 96) false)))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-17 / 32) true)))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-103 / 192) true))
              (Tree.witness (-95 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-97 / 192) true))
              (Tree.witness (-23 / 48) true))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-1 / 2) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-17 / 32) true))
              (Tree.witness (-1 / 2) true))
            (Tree.witness (-96 / 95) true))
          (Tree.witness (-64 / 63) true)))))

private theorem cover2RRLRLLLRLRRRLLRLRR : Exterior true false true (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover2RRLRLLLRLRRRLLRLRRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRRRLLRLR : Exterior true false true (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 2), (-3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLLLRLRRRLLRLRL) (hr.symm ▸ cover2RRLRLLLRLRRRLLRLRR)


private theorem cover2RRLRLLLRLRRRLLRL : Exterior true false true (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLLRLRRRLLRLL) (hr.symm ▸ cover2RRLRLLLRLRRRLLRLR)

private def cover2RRLRLLLRLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 96) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (-47 / 96) true)
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-103 / 192) true))
                  (Tree.witness (-31 / 64) true))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-103 / 192) true)))))))
        (Tree.split
          (Tree.witness (-1 / 12) false)
          (Tree.witness (-95 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-53 / 96) true)))
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-55 / 96) true))
                  (Tree.witness (-49 / 96) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.witness (-96 / 95) true)))
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.witness (-64 / 63) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 43) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-25 / 48) true)))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-25 / 48) true))
                  (Tree.witness (-95 / 192) true)))
              (Tree.witness (-24 / 23) true))
            (Tree.witness (-24 / 23) true))))
      (Tree.witness (-96 / 95) true)))

private theorem cover2RRLRLLLRLRRRLLRR : Exterior true false true (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover2RRLRLLLRLRRRLLRRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRRRLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLLRLRRRLLRL) (hr.symm ▸ cover2RRLRLLLRLRRRLLRR)


private theorem cover2RRLRLLLRLRRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLLRLRRRLLL) (hr.symm ▸ cover2RRLRLLLRLRRRLLR)

private def cover2RRLRLLLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-7 / 96) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-89 / 192) true)
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-192 / 191) true))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.split
                  (Tree.witness (-1 / 2) true)
                  (Tree.split
                    (Tree.witness (-47 / 96) true)
                    (Tree.witness (-32 / 31) true)))))
            (Tree.witness (-11 / 24) true))))
      (Tree.witness (-5 / 64) false)))

private theorem cover2RRLRLLLRLRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover2RRLRLLLRLRRRLRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLLRLRRRLL) (hr.symm ▸ cover2RRLRLLLRLRRRLR)

private def cover2RRLRLLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-64 / 31) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (-33 / 64) true))
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))))
              (Tree.witness (-192 / 89) false))
            (Tree.witness (-1) true))
          (Tree.witness (-64 / 63) true))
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
                        (Tree.witness (-33 / 64) true))
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true))))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.witness (-96 / 95) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 29) false)
              (Tree.witness (-89 / 192) true))
            (Tree.witness (-192 / 91) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 85) false)
              (Tree.split
                (Tree.witness (-7 / 96) false)
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.split
                    (Tree.witness (-1 / 2) true)
                    (Tree.witness (-96 / 91) true)))))
            (Tree.witness (-24 / 23) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-97 / 192) true)
                    (Tree.witness (-32 / 31) true))
                  (Tree.witness (-17 / 192) false)))
              (Tree.witness (-7 / 64) false))
            (Tree.witness (-64 / 61) true))
          (Tree.witness (-64 / 61) true)))))

private theorem cover2RRLRLLLRLRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2RRLRLLLRLRRRRTree (by decide +kernel)


private theorem cover2RRLRLLLRLRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLLLRLRRRL) (hr.symm ▸ cover2RRLRLLLRLRRRR)


private theorem cover2RRLRLLLRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLLRLRRL) (hr.symm ▸ cover2RRLRLLLRLRRR)


private theorem cover2RRLRLLLRLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLLRLRL) (hr.symm ▸ cover2RRLRLLLRLRR)


private theorem cover2RRLRLLLRL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLLRLL) (hr.symm ▸ cover2RRLRLLLRLR)

private def cover2RRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 192) false)
        (Tree.split
          (Tree.witness (-3 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 64) false)
                (Tree.witness (-1 / 32) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 96) false)
                    (Tree.witness (-192 / 97) false))
                  (Tree.witness (11 / 16) false))
                (Tree.witness (-1 / 24) false)))
            (Tree.witness (-1 / 32) false))))
      (Tree.witness (-5 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 16) true)
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 64) true)
                    (Tree.witness (-192 / 97) false))
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.witness (-192 / 95) false)))
                (Tree.split
                  (Tree.witness (-5 / 96) false)
                  (Tree.split
                    (Tree.witness (-7 / 96) false)
                    (Tree.witness (-192 / 89) false))))
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.split
                    (Tree.witness (-31 / 64) true)
                    (Tree.witness (-24 / 11) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.witness (-17 / 192) false))
              (Tree.witness (-97 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-91 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 64) false)
              (Tree.witness (-23 / 48) true))
            (Tree.witness (-89 / 192) true)))
        (Tree.split
          (Tree.witness (-19 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 12) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.split
                    (Tree.witness (-89 / 192) true)
                    (Tree.witness (-16 / 7) false)))
                (Tree.witness (-7 / 64) false)))
            (Tree.witness (-7 / 64) false))))))

private theorem cover2RRLRLLLRR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2RRLRLLLRRTree (by decide +kernel)


private theorem cover2RRLRLLLR : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLLRL) (hr.symm ▸ cover2RRLRLLLRR)

public theorem cover2RRLRLLLR_checked : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := cover2RRLRLLLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true)))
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (15679283 / 100000000) false)))))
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
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 149) false))
              (Tree.witness (192 / 41) true)))))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-192 / 149) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-59 / 96) true))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (192 / 41) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true)))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (-192 / 149) false))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (192 / 41) true)))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (5 / 32) false)
                            (Tree.witness (-39 / 64) true))))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (192 / 41) true))))))
      (Tree.witness (192 / 41) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (137 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (192 / 41) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (5 / 32) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-48 / 37) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (5 / 32) false)))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true)))))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-48 / 37) false)))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (5 / 32) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (137 / 512), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (305 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (305 / 512), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (-59 / 96) true)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-39 / 64) true))
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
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
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (-59 / 96) true)
                          (Tree.witness (192 / 41) true)))
                      (Tree.witness (-59 / 96) true))))))
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-59 / 96) true))))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-59 / 96) true))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-48 / 37) false))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true)))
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
              (Tree.witness (192 / 41) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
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
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-48 / 37) false)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-48 / 37) false)))))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.witness (-48 / 37) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (192 / 41) true))
          (Tree.witness (-48 / 37) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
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
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-48 / 37) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-48 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (192 / 41) true))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-48 / 37) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (5 / 32) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-192 / 149) false)))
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
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-48 / 37) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-48 / 37) false))))
        (Tree.witness (-1638027 / 6250000) true))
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-48 / 37) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (267 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (267 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-192 / 149) false))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (5 / 32) false))
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-48 / 37) false)))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (192 / 41) true))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-48 / 37) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (267 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (267 / 512), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLRTree : Tree :=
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
              (Tree.witness (192 / 41) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true)))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-48 / 37) false)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLL

end CFM.Six.PhaseCover
