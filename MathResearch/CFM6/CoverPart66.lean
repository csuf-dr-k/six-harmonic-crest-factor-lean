module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-17 / 48) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-17 / 48) true))))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-1 / 64) false)
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.witness (-7 / 192) false))))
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
                        (Tree.witness (85 / 96) false)
                        (Tree.witness (-1) true))))
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 24) false)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.split
                        (Tree.witness (-35 / 96) true)
                        (Tree.witness (-1) true)))
                    (Tree.witness (-73 / 192) true)))
                (Tree.witness (5 / 6) false))
              (Tree.witness (-7 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-64 / 63) true)
            (Tree.witness (-192 / 179) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-192 / 179) true)))))
    (Tree.witness (-1) true))

private theorem cover2RRLRLLRLLL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover2RRLRLLRLLLTree (by decide +kernel)

private def cover2RRLRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (61 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 169) false)
                (Tree.witness (-71 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (47 / 48) false))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-37 / 96) true))))
            (Tree.witness (-64 / 63) true)))
        (Tree.witness (61 / 64) false))
      (Tree.witness (-73 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (61 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (89 / 96) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (91 / 96) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (169 / 192) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (89 / 96) false))))
            (Tree.witness (59 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 47) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (47 / 48) false)
                    (Tree.witness (-1) true))))
              (Tree.witness (-32 / 31) true))
            (Tree.witness (-192 / 191) true)))
        (Tree.split
          (Tree.witness (11 / 12) false)
          (Tree.split
            (Tree.split
              (Tree.witness (61 / 64) false)
              (Tree.split
                (Tree.witness (31 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (179 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-41 / 96) true)
                        (Tree.split
                          (Tree.witness (187 / 192) false)
                          (Tree.witness (-43 / 96) true)))
                      (Tree.witness (61 / 64) false)))
                  (Tree.witness (59 / 64) false))))
            (Tree.witness (181 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.witness (83 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-77 / 192) true))
                (Tree.witness (-27 / 64) true)))
            (Tree.witness (-192 / 175) true)))
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-79 / 192) true)
                    (Tree.witness (-192 / 181) true))
                  (Tree.witness (-85 / 192) true))
                (Tree.witness (-29 / 64) true))))))))

private theorem cover2RRLRLLRLLRLL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2RRLRLLRLLRLLTree (by decide +kernel)

private def cover2RRLRLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (173 / 192) false)
          (Tree.witness (-1) true))
        (Tree.witness (59 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.witness (-96 / 91) true))
        (Tree.witness (15 / 16) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (85 / 96) false)
          (Tree.witness (-1) true))
        (Tree.witness (11 / 12) false))
      (Tree.split
        (Tree.split
          (Tree.witness (53 / 64) false)
          (Tree.witness (-96 / 91) true))
        (Tree.split
          (Tree.witness (53 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 48) false)
              (Tree.split
                (Tree.witness (7 / 8) false)
                (Tree.witness (-41 / 96) true)))
            (Tree.witness (55 / 64) false))))))

private theorem cover2RRLRLLRLLRLR : Exterior true false true (⟨(0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2RRLRLLRLLRLRTree (by decide +kernel)


private theorem cover2RRLRLLRLLRL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (3 / 4), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLRLLRLL) (hr.symm ▸ cover2RRLRLLRLLRLR)

private def cover2RRLRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (64 / 57) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 181) true)
                (Tree.split
                  (Tree.witness (32 / 27) false)
                  (Tree.witness (-96 / 91) true)))
              (Tree.witness (-192 / 187) true))))
        (Tree.split
          (Tree.witness (-3 / 64) false)
          (Tree.split
            (Tree.witness (-13 / 32) true)
            (Tree.witness (-32 / 29) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 55) false)
                  (Tree.split
                    (Tree.witness (-24 / 23) true)
                    (Tree.witness (23 / 24) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (31 / 32) false))
                  (Tree.split
                    (Tree.witness (-48 / 47) true)
                    (Tree.witness (63 / 64) false))))
              (Tree.split
                (Tree.witness (1) false)
                (Tree.split
                  (Tree.witness (192 / 79) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (15 / 16) false)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (63 / 64) false))
                  (Tree.witness (-96 / 91) true))
                (Tree.witness (-24 / 23) true))
              (Tree.witness (-48 / 47) true))))
        (Tree.split
          (Tree.witness (-11 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 192) false)
                    (Tree.witness (-89 / 192) true))
                  (Tree.witness (-89 / 192) true)))
              (Tree.split
                (Tree.witness (-8 / 7) true)
                (Tree.witness (-192 / 167) true)))
            (Tree.witness (-48 / 43) true)))))
    (Tree.split
      (Tree.witness (-192 / 175) true)
      (Tree.witness (-192 / 175) true)))

private theorem cover2RRLRLLRLLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover2RRLRLLRLLRRTree (by decide +kernel)


private theorem cover2RRLRLLRLLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLRLLRL) (hr.symm ▸ cover2RRLRLLRLLRR)


private theorem cover2RRLRLLRLL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLRLLL) (hr.symm ▸ cover2RRLRLLRLLR)

private def cover2RRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 24) false)
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 96) false)
              (Tree.split
                (Tree.witness (11 / 16) false)
                (Tree.witness (-5 / 96) false)))
            (Tree.witness (-1 / 24) false))))
      (Tree.witness (-5 / 96) false))
    (Tree.split
      (Tree.witness (-37 / 96) true)
      (Tree.split
        (Tree.witness (-13 / 192) false)
        (Tree.split
          (Tree.witness (-6 / 5) true)
          (Tree.split
            (Tree.witness (-64 / 55) true)
            (Tree.witness (-3 / 32) false))))))

private theorem cover2RRLRLLRLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2RRLRLLRLRTree (by decide +kernel)


private theorem cover2RRLRLLRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLRLL) (hr.symm ▸ cover2RRLRLLRLR)

private def cover2RRLRLLRRLLTree : Tree :=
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
                    (Tree.witness (-7 / 192) false))
                  (Tree.witness (-64 / 63) true))
                (Tree.witness (73 / 96) false))
              (Tree.witness (-1) true))))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true))
    (Tree.witness (-1) true))

private theorem cover2RRLRLLRRLL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover2RRLRLLRRLLTree (by decide +kernel)

private def cover2RRLRLLRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (15 / 16) false)
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (57 / 64) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (173 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (61 / 64) false)
                    (Tree.witness (-77 / 192) true))
                  (Tree.witness (-96 / 95) true))
                (Tree.witness (-64 / 63) true)))))
        (Tree.witness (-64 / 31) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (15 / 16) false))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (57 / 64) false)))
        (Tree.witness (-1) true)))
    (Tree.witness (-1) true))

private theorem cover2RRLRLLRRLRLLLLL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover2RRLRLLRRLRLLLLLTree (by decide +kernel)

private def cover2RRLRLLRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (91 / 96) false)
              (Tree.split
                (Tree.witness (-96 / 47) false)
                (Tree.witness (31 / 32) false)))
            (Tree.witness (179 / 192) false))
          (Tree.split
            (Tree.witness (-32 / 15) false)
            (Tree.witness (175 / 192) false))))
      (Tree.witness (91 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (187 / 192) false)
              (Tree.witness (-1) true))
            (Tree.witness (61 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (61 / 64) false)
                  (Tree.split
                    (Tree.witness (95 / 96) false)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-29 / 64) true))))
                (Tree.witness (91 / 96) false))
              (Tree.witness (-24 / 23) true))
            (Tree.witness (91 / 96) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (185 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 32) false)
                  (Tree.witness (-1) true))
                (Tree.witness (47 / 48) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 15) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (89 / 96) false)
                  (Tree.witness (-32 / 15) false))
                (Tree.witness (89 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (187 / 192) false)
                    (Tree.split
                      (Tree.witness (-192 / 185) true)
                      (Tree.witness (-95 / 192) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (23 / 24) false))
                    (Tree.witness (-64 / 29) false)))
                (Tree.split
                  (Tree.witness (91 / 96) false)
                  (Tree.witness (-64 / 63) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (187 / 192) false)
          (Tree.split
            (Tree.witness (-24 / 23) true)
            (Tree.witness (29 / 32) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (185 / 192) false))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (29 / 32) false)
              (Tree.witness (-24 / 23) true)))))))

private theorem cover2RRLRLLRRLRLLLLR : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 cover2RRLRLLRRLRLLLLRTree (by decide +kernel)


private theorem cover2RRLRLLRRLRLLLL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLRRLRLLLLL) (hr.symm ▸ cover2RRLRLLRRLRLLLLR)

private def cover2RRLRLLRRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.witness (-96 / 95) true))
            (Tree.split
              (Tree.witness (55 / 64) false)
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.split
                    (Tree.witness (-96 / 95) true)
                    (Tree.witness (-27 / 64) true))))))
          (Tree.witness (-79 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-48 / 23) false)
              (Tree.split
                (Tree.witness (-48 / 23) false)
                (Tree.witness (-192 / 191) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (49 / 64) false)
              (Tree.witness (-48 / 47) true))
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.witness (-24 / 23) true)))))))
      (Tree.split
        (Tree.witness (161 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (77 / 96) false)
              (Tree.witness (-1) true)))
          (Tree.witness (13 / 16) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 91) true)
          (Tree.witness (-13 / 192) false))
        (Tree.witness (-16 / 15) true))
      (Tree.witness (-64 / 61) true)))

private theorem cover2RRLRLLRRLRLLLRL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover2RRLRLLRRLRLLLRLTree (by decide +kernel)

private def cover2RRLRLLRRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 29) false)
          (Tree.witness (59 / 64) false))
        (Tree.witness (-43 / 96) true)))
    (Tree.split
      (Tree.witness (161 / 192) false)
      (Tree.split
        (Tree.witness (85 / 96) false)
        (Tree.witness (5 / 6) false))))

private theorem cover2RRLRLLRRLRLLLRRL : Exterior true false true (⟨(0), (1 / 8), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 cover2RRLRLLRRLRLLLRRLTree (by decide +kernel)

private def cover2RRLRLLRRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (-96 / 91) true)))
          (Tree.witness (-15 / 32) true))
        (Tree.witness (-15 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 43) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 47) true)
                  (Tree.witness (-7 / 16) true))
                (Tree.witness (-96 / 95) true)))
            (Tree.witness (-192 / 187) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.witness (-96 / 43) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.witness (-192 / 85) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 47) true)
                    (Tree.witness (-31 / 64) true))
                  (Tree.witness (-23 / 48) true))
                (Tree.split
                  (Tree.witness (-192 / 181) true)
                  (Tree.witness (-29 / 64) true))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.witness (-192 / 181) true)))
          (Tree.witness (-31 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.witness (-192 / 179) true))
              (Tree.witness (55 / 64) false))
            (Tree.witness (-32 / 31) true))
          (Tree.witness (173 / 192) false))
        (Tree.witness (-41 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 187) true)
          (Tree.split
            (Tree.witness (43 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 64) false)
                  (Tree.witness (-43 / 96) true))
                (Tree.witness (-64 / 61) true))
              (Tree.witness (-16 / 15) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (-96 / 91) true))
              (Tree.witness (-16 / 15) true))
            (Tree.witness (-32 / 31) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.witness (27 / 32) false))
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.witness (-8 / 7) true)))))))

private theorem cover2RRLRLLRRLRLLLRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 cover2RRLRLLRRLRLLLRRRTree (by decide +kernel)


private theorem cover2RRLRLLRRLRLLLRR : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(0), (1 / 8), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLRRLRLLLRRL) (hr.symm ▸ cover2RRLRLLRRLRLLLRRR)


private theorem cover2RRLRLLRRLRLLLR : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLRRLRLLLRL) (hr.symm ▸ cover2RRLRLLRRLRLLLRR)


private theorem cover2RRLRLLRRLRLLL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLRRLRLLLL) (hr.symm ▸ cover2RRLRLLRRLRLLLR)

private def cover2RRLRLLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 31) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (61 / 64) false))
              (Tree.witness (-32 / 15) false))
            (Tree.witness (-64 / 63) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-48 / 23) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (-32 / 15) false))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 31) false)
          (Tree.witness (-192 / 187) true))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.witness (-96 / 43) false)
        (Tree.split
          (Tree.witness (-192 / 85) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 7) false)
              (Tree.split
                (Tree.witness (-96 / 95) true)
                (Tree.witness (-96 / 41) false)))
            (Tree.witness (-48 / 47) true))))))

private theorem cover2RRLRLLRRLRLLR : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2RRLRLLRRLRLLRTree (by decide +kernel)


private theorem cover2RRLRLLRRLRLL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLLRRLRLLL) (hr.symm ▸ cover2RRLRLLRRLRLLR)

private def cover2RRLRLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 47) true)
        (Tree.split
          (Tree.witness (29 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (181 / 192) false)
              (Tree.split
                (Tree.witness (96 / 41) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (175 / 192) false))))
            (Tree.split
              (Tree.witness (59 / 64) false)
              (Tree.witness (-192 / 185) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (51 / 64) false)
          (Tree.witness (-48 / 47) true))
        (Tree.split
          (Tree.witness (13 / 16) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 61) true)
                  (Tree.witness (55 / 64) false))
                (Tree.split
                  (Tree.witness (-192 / 175) true)
                  (Tree.witness (27 / 32) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 191) true)
                  (Tree.split
                    (Tree.witness (27 / 32) false)
                    (Tree.witness (-24 / 23) true)))
                (Tree.split
                  (Tree.witness (-64 / 61) true)
                  (Tree.split
                    (Tree.witness (155 / 192) false)
                    (Tree.witness (-12 / 11) true)))))
            (Tree.split
              (Tree.witness (161 / 192) false)
              (Tree.witness (-64 / 57) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (59 / 64) false))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (169 / 192) false)))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 41) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (27 / 32) false)))
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 85) false)
                (Tree.witness (77 / 96) false))
              (Tree.witness (-192 / 89) false))
            (Tree.split
              (Tree.witness (51 / 64) false)
              (Tree.witness (-96 / 89) true)))
          (Tree.witness (-64 / 59) true)))))

private theorem cover2RRLRLLRRLRLR : Exterior true false true (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2RRLRLLRRLRLRTree (by decide +kernel)


private theorem cover2RRLRLLRRLRL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLRRLRLL) (hr.symm ▸ cover2RRLRLLRRLRLR)

private def cover2RRLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (12 / 11) false))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (31 / 32) false)
                          (Tree.split
                            (Tree.witness (63 / 64) false)
                            (Tree.witness (-29 / 64) true)))
                        (Tree.witness (31 / 32) false))
                      (Tree.witness (-96 / 91) true))))
                (Tree.witness (-64 / 61) true))
              (Tree.witness (-24 / 23) true))
            (Tree.witness (-192 / 191) true)))
        (Tree.split
          (Tree.witness (-192 / 191) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 31) true)
                    (Tree.split
                      (Tree.witness (-29 / 64) true)
                      (Tree.witness (-192 / 173) true)))
                  (Tree.witness (-85 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-15 / 32) true)
                          (Tree.witness (-96 / 91) true))
                        (Tree.witness (-192 / 181) true))
                      (Tree.witness (-192 / 185) true)))
                  (Tree.split
                    (Tree.witness (-1 / 12) false)
                    (Tree.witness (-43 / 96) true))))
              (Tree.witness (-192 / 169) true))
            (Tree.witness (-12 / 11) true))))
      (Tree.witness (-96 / 89) true))
    (Tree.witness (-96 / 89) true))

private theorem cover2RRLRLLRRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover2RRLRLLRRLRRTree (by decide +kernel)


private theorem cover2RRLRLLRRLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLRRLRL) (hr.symm ▸ cover2RRLRLLRRLRR)


private theorem cover2RRLRLLRRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLRRLL) (hr.symm ▸ cover2RRLRLLRRLR)

private def cover2RRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (2 / 3) false)
            (Tree.split
              (Tree.witness (45 / 64) false)
              (Tree.witness (-11 / 192) false)))
          (Tree.witness (-3 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (121 / 192) false)
              (Tree.witness (-1) true)))
          (Tree.witness (29 / 48) false)))
      (Tree.witness (2 / 3) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 16) false)
        (Tree.witness (-1) true))
      (Tree.witness (-24 / 23) true)))

private theorem cover2RRLRLLRRRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 cover2RRLRLLRRRLTree (by decide +kernel)

private def cover2RRLRLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 12) true)
            (Tree.witness (25 / 32) false))
          (Tree.witness (-13 / 192) false))
        (Tree.witness (-85 / 192) true))
      (Tree.witness (-85 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (133 / 192) false)
                  (Tree.witness (-64 / 29) false))
                (Tree.witness (-77 / 192) true))
              (Tree.witness (-48 / 23) false))
            (Tree.witness (45 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.witness (-1 / 12) false))
              (Tree.witness (-1) true))
            (Tree.witness (-96 / 91) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (-192 / 89) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 48) false)
                    (Tree.split
                      (Tree.witness (-96 / 43) false)
                      (Tree.witness (143 / 192) false)))
                  (Tree.witness (-43 / 96) true))
                (Tree.witness (-29 / 64) true))
              (Tree.witness (-64 / 29) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-85 / 192) true)
                    (Tree.witness (-7 / 96) false))
                  (Tree.witness (-47 / 96) true))
                (Tree.witness (-23 / 48) true))
              (Tree.witness (-96 / 43) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 59) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-91 / 192) true)
                      (Tree.split
                        (Tree.witness (-91 / 192) true)
                        (Tree.witness (-192 / 85) false)))
                    (Tree.split
                      (Tree.witness (-89 / 192) true)
                      (Tree.witness (-32 / 29) true))))
                (Tree.witness (-7 / 16) true))
              (Tree.witness (-16 / 7) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (2 / 3) false)
          (Tree.split
            (Tree.witness (-1 / 12) false)
            (Tree.split
              (Tree.witness (-17 / 192) false)
              (Tree.witness (119 / 192) false))))
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 24) true)
                      (Tree.witness (41 / 64) false))
                    (Tree.witness (-3 / 32) false))
                  (Tree.witness (-31 / 64) true))
                (Tree.witness (-15 / 32) true))))))))

private theorem cover2RRLRLLRRRRLL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 cover2RRLRLLRRRRLLTree (by decide +kernel)

private def cover2RRLRLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 192) false)
              (Tree.witness (-12 / 11) true))
            (Tree.witness (145 / 192) false)))
        (Tree.split
          (Tree.witness (49 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 173) true)
                  (Tree.witness (-43 / 96) true))
                (Tree.witness (-29 / 64) true)))
            (Tree.witness (77 / 96) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.witness (-5 / 64) false))
        (Tree.witness (-89 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 48) false)
          (Tree.witness (-48 / 47) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (143 / 192) false)
              (Tree.witness (-16 / 7) false))
            (Tree.witness (17 / 24) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 185) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-29 / 64) true)
                        (Tree.witness (-192 / 175) true))
                      (Tree.witness (49 / 64) false))
                    (Tree.witness (-96 / 89) true)))
                (Tree.split
                  (Tree.witness (-32 / 29) true)
                  (Tree.witness (-43 / 96) true)))
              (Tree.witness (-192 / 173) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 29) true)
                (Tree.witness (49 / 64) false))
              (Tree.witness (-96 / 89) true)))))
      (Tree.split
        (Tree.witness (59 / 96) false)
        (Tree.split
          (Tree.witness (11 / 16) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (21 / 32) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-15 / 32) true)
                      (Tree.witness (2 / 3) false))
                    (Tree.witness (-192 / 173) true)))
                (Tree.split
                  (Tree.witness (29 / 48) false)
                  (Tree.witness (-31 / 64) true))))
            (Tree.split
              (Tree.witness (139 / 192) false)
              (Tree.split
                (Tree.witness (-192 / 169) true)
                (Tree.witness (61 / 96) false))))))))

private theorem cover2RRLRLLRRRRLR : Exterior true false true (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 cover2RRLRLLRRRRLRTree (by decide +kernel)


private theorem cover2RRLRLLRRRRL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLLRRRRLL) (hr.symm ▸ cover2RRLRLLRRRRLR)

private def cover2RRLRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 192) false)
                    (Tree.witness (-11 / 24) true))
                  (Tree.witness (-11 / 24) true))
                (Tree.split
                  (Tree.witness (-32 / 31) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-96 / 41) false))))
              (Tree.witness (-192 / 167) true))
            (Tree.witness (-192 / 175) true)))
        (Tree.witness (-3 / 32) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 83) true)
        (Tree.witness (-19 / 192) false))
      (Tree.split
        (Tree.witness (-64 / 59) true)
        (Tree.split
          (Tree.witness (-32 / 31) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 96) false)
                (Tree.witness (-32 / 29) true))
              (Tree.witness (-8 / 7) true))
            (Tree.witness (-50000000 / 38852541) true))))))

private theorem cover2RRLRLLRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 cover2RRLRLLRRRRRTree (by decide +kernel)


private theorem cover2RRLRLLRRRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLLRRRRL) (hr.symm ▸ cover2RRLRLLRRRRR)


private theorem cover2RRLRLLRRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLLRRRL) (hr.symm ▸ cover2RRLRLLRRRR)


private theorem cover2RRLRLLRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLLRRL) (hr.symm ▸ cover2RRLRLLRRR)


private theorem cover2RRLRLLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLLRL) (hr.symm ▸ cover2RRLRLLRR)

public theorem cover2RRLRLLR_checked : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover2RRLRLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-17 / 64) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-17 / 64) true)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))))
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
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 149) false))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-192 / 149) false)))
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
              (Tree.witness (25000000 / 5300587) true))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 149) false)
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
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 149) false)))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRRRTree : Tree :=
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
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 38852541) false)))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-60607241 / 100000000) true))))))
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
            (Tree.witness (-39 / 64) true)))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLRTree : Tree :=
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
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
        (Tree.witness (-121 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (25000000 / 5300587) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-48 / 37) false))))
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
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-64 / 49) false))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-64 / 49) false)))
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
                            (Tree.witness (-96 / 73) false))))
                      (Tree.witness (7 / 48) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true)))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-64 / 49) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))))))
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRLTree : Tree :=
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
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (7 / 48) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRRLTree : Tree :=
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
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (7 / 48) false))
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))))))
              (Tree.witness (7 / 48) false))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-64 / 49) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 48) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (7 / 48) false))
                      (Tree.witness (-96 / 73) false)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (7 / 48) false))))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (9 / 64) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (7 / 48) false)))
              (Tree.witness (7 / 48) false))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-48 / 37) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRR
private def cover5LLRRRRRRRLRLLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-64 / 49) false))
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-21 / 32) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-43 / 64) true))
      (Tree.witness (-133 / 192) true))
    (Tree.witness (-133 / 192) true))

private theorem cover5LLRRRRRRRLRLLRRRRRLL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRRRRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRRRRRLL_checked : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLRRRRRLL
private def cover5LLRRRRRRRLRRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 143) false)
    (Tree.witness (-131 / 192) true))

private theorem cover5LLRRRRRRRLRRLRRLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.witness (192 / 119) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-96 / 71) false))
              (Tree.witness (48 / 11) true)))))
      (Tree.witness (-192 / 143) false))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.witness (-64 / 47) false))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (64 / 15) true)))
          (Tree.witness (-4 / 3) false))
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.split
                      (Tree.witness (-21 / 32) true)
                      (Tree.witness (-64 / 47) false)))
                  (Tree.witness (48 / 11) true))
                (Tree.witness (-2 / 3) true))))
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-11 / 16) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (64 / 15) true))))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-21 / 32) true))
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.witness (-96 / 71) false))
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.witness (64 / 15) true))
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.witness (192 / 47) true)))
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (-65 / 96) true)))
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 47) true)
                          (Tree.witness (-21 / 32) true))
                        (Tree.witness (-61 / 192) true))))
                  (Tree.witness (64 / 15) true))))))
        (Tree.witness (48 / 11) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (64 / 15) true))))
        (Tree.witness (-64 / 47) false))
      (Tree.witness (-4 / 3) false))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.witness (48 / 11) true)))
      (Tree.witness (-192 / 143) false)))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 16) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.witness (-65 / 96) true))
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (96 / 23) true)))
          (Tree.witness (-64 / 47) false))
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (-65 / 96) true))))
          (Tree.witness (-131 / 192) true))
        (Tree.witness (-11 / 16) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-131 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.witness (-48 / 35) false)
                        (Tree.witness (96 / 23) true)))
                    (Tree.witness (-64 / 47) false))
                  (Tree.witness (96 / 23) true))))
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 35) false)
                        (Tree.split
                          (Tree.witness (-48 / 35) false)
                          (Tree.split
                            (Tree.witness (-9 / 32) true)
                            (Tree.witness (96 / 23) true))))
                      (Tree.split
                        (Tree.witness (1 / 8) false)
                        (Tree.witness (-53 / 192) true)))
                    (Tree.witness (-64 / 47) false))
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.witness (-64 / 47) false))))))
          (Tree.witness (-96 / 71) false))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.witness (64 / 15) true)))
          (Tree.witness (-64 / 47) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.witness (96 / 23) true))
                      (Tree.split
                        (Tree.witness (-2 / 3) true)
                        (Tree.split
                          (Tree.witness (96 / 23) true)
                          (Tree.witness (1 / 8) false))))
                    (Tree.split
                      (Tree.witness (-2 / 3) true)
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.split
                          (Tree.witness (-48 / 35) false)
                          (Tree.witness (-65 / 96) true)))))
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-131 / 192) true)))
                (Tree.witness (-43 / 64) true)))
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-192 / 139) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (1 / 8) false))
                    (Tree.witness (-65 / 96) true)))
                (Tree.witness (23 / 192) false))))
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-131 / 192) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLLR)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLRTree : Tree :=
  (Tree.witness (-64 / 47) false)

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRLRLR)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRLRRTree : Tree :=
  (Tree.witness (-43 / 64) true)

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLRLRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRLR)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-48 / 35) false))
              (Tree.witness (64 / 15) true)))
          (Tree.witness (96 / 23) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-64 / 47) false))
              (Tree.witness (64 / 15) true))))
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (192 / 47) true))))))
    (Tree.witness (96 / 23) true))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (-48 / 35) false)
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (96 / 23) true))))
        (Tree.witness (48 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-43 / 64) true))
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-48 / 35) false)
                          (Tree.witness (-65 / 96) true))
                        (Tree.witness (96 / 23) true)))
                    (Tree.witness (-48 / 35) false))
                  (Tree.witness (96 / 23) true))
                (Tree.witness (-127 / 192) true))
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-55 / 192) true)
                          (Tree.witness (-43 / 64) true))
                        (Tree.witness (-29 / 96) true))))
                  (Tree.witness (64 / 15) true))))))
        (Tree.witness (64 / 15) true)))
    (Tree.witness (96 / 23) true))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (96 / 23) true)))
          (Tree.witness (-7 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 35) false)
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (64 / 15) true))))
        (Tree.split
          (Tree.witness (-48 / 35) false)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (192 / 47) true))))))
    (Tree.witness (96 / 23) true))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (96 / 23) true))
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (96 / 23) true)))
                (Tree.witness (-7 / 24) true))))
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (-7 / 24) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-65 / 96) true))
                  (Tree.witness (-65 / 96) true))
                (Tree.witness (-55 / 192) true))))
          (Tree.witness (96 / 23) true)))
      (Tree.witness (96 / 23) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (96 / 23) true))
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.witness (-192 / 139) false)))))
                (Tree.witness (-7 / 24) true))
              (Tree.witness (-9 / 32) true)))
          (Tree.witness (192 / 47) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-7 / 24) true))
              (Tree.witness (1 / 8) false)))
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (192 / 47) true))))))
      (Tree.witness (-55 / 192) true)))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (41 / 64), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (41 / 64), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (192 / 47) true))
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-9 / 32) true)))
          (Tree.witness (-48 / 35) false))
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.witness (-43 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (-65 / 96) true)))
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-43 / 64) true))))
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-65 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.witness (192 / 47) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (27 / 32), (55 / 64), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (27 / 32), (55 / 64), (7 / 16), (15 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-7 / 24) true)))
          (Tree.witness (-64 / 47) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-2 / 3) true))
                  (Tree.witness (-43 / 64) true)))))
          (Tree.witness (-48 / 35) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-65 / 96) true))))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.witness (-55 / 192) true)))
          (Tree.witness (-43 / 64) true))
        (Tree.witness (-65 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (-19 / 64) true)))))
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-43 / 64) true)))
              (Tree.witness (-19 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-65 / 96) true))
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-7 / 24) true)))))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (55 / 64), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (55 / 64), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 3 = (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (27 / 32), (55 / 64), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 3 = (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (55 / 64), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (41 / 64), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (41 / 64), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRLR)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 23) true)
    (Tree.split
      (Tree.witness (96 / 23) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.witness (-11 / 16) true))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-11 / 16) true))
        (Tree.witness (96 / 23) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-15 / 64), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-15 / 64), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-15 / 64), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-15 / 64), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRLR)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-59 / 192) true)
      (Tree.witness (64 / 15) true))
    (Tree.split
      (Tree.witness (-29 / 96) true)
      (Tree.witness (96 / 23) true)))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLLR)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 35) false)
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.witness (-96 / 71) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.witness (-64 / 47) false))
                  (Tree.witness (64 / 15) true))
                (Tree.witness (-21 / 32) true)))
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 139) false)
                  (Tree.witness (192 / 47) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-65 / 96) true)
                        (Tree.witness (-19 / 64) true))
                      (Tree.split
                        (Tree.witness (-65 / 96) true)
                        (Tree.witness (-19 / 64) true)))
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-65 / 96) true)))))
          (Tree.witness (-2 / 3) true))
        (Tree.witness (-43 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-61 / 192) true))
            (Tree.witness (-192 / 139) false)))
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (96 / 23) true))
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (96 / 23) true)))
              (Tree.witness (-61 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-2 / 3) true))
                  (Tree.witness (-43 / 64) true)))
              (Tree.witness (-5 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-127 / 192) true))
                  (Tree.witness (-2 / 3) true)))
              (Tree.witness (-5 / 16) true))))
        (Tree.witness (192 / 47) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 35) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-65 / 96) true)
                      (Tree.witness (-19 / 64) true))
                    (Tree.split
                      (Tree.witness (-43 / 64) true)
                      (Tree.witness (-19 / 64) true)))
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-2 / 3) true))))
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-2 / 3) true)
                      (Tree.witness (-29 / 96) true))
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (-48 / 35) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.split
                        (Tree.witness (-192 / 139) false)
                        (Tree.witness (-65 / 96) true)))
                    (Tree.split
                      (Tree.witness (-131 / 192) true)
                      (Tree.split
                        (Tree.witness (-192 / 139) false)
                        (Tree.witness (-65 / 96) true))))
                  (Tree.witness (-131 / 192) true))))))
        (Tree.witness (-64 / 47) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.witness (-11 / 16) true)))
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.witness (-131 / 192) true))))
        (Tree.witness (-11 / 16) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.witness (-48 / 35) false))
      (Tree.split
        (Tree.witness (96 / 23) true)
        (Tree.witness (-192 / 139) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (-65 / 96) true))
                      (Tree.witness (-59 / 192) true))))))
            (Tree.witness (-61 / 192) true))
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.witness (-5 / 16) true))
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.witness (-5 / 16) true))))
      (Tree.split
        (Tree.witness (192 / 47) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-65 / 96) true))
            (Tree.witness (192 / 47) true))
          (Tree.split
            (Tree.witness (-32 / 23) false)
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-32 / 23) false))
                (Tree.witness (96 / 23) true))))))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRRR)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (27 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (27 / 32), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRLR)

private def cover5LLRRRRRRRLRRLRRLLRLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 15) true)
    (Tree.split
      (Tree.witness (96 / 23) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.witness (-133 / 192) true))
        (Tree.witness (96 / 23) true))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLRLRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRRR)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRRR)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLLR)

private def cover5LLRRRRRRRLRRLRRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-127 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.witness (-4 / 3) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (-192 / 143) false))
                    (Tree.witness (64 / 15) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-125 / 192) true)
                        (Tree.split
                          (Tree.witness (-43 / 64) true)
                          (Tree.witness (-5 / 16) true)))
                      (Tree.witness (-2 / 3) true))
                    (Tree.witness (-43 / 64) true))))
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.split
                  (Tree.witness (-48 / 35) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-43 / 64) true)
                          (Tree.witness (192 / 47) true))
                        (Tree.split
                          (Tree.witness (-2 / 3) true)
                          (Tree.split
                            (Tree.witness (-59 / 192) true)
                            (Tree.split
                              (Tree.witness (-61 / 192) true)
                              (Tree.witness (-2 / 3) true)))))
                      (Tree.witness (-127 / 192) true))
                    (Tree.witness (-2 / 3) true)))))
            (Tree.witness (-96 / 71) false))
          (Tree.witness (-125 / 192) true))))
    (Tree.split
      (Tree.witness (-192 / 143) false)
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.split
                  (Tree.witness (-64 / 47) false)
                  (Tree.split
                    (Tree.witness (-192 / 139) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (-32 / 23) false))
                      (Tree.witness (-131 / 192) true)))))
              (Tree.witness (-192 / 139) false))
            (Tree.witness (-192 / 143) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.split
                  (Tree.witness (-48 / 35) false)
                  (Tree.witness (-65 / 96) true))))
            (Tree.witness (-11 / 16) true))))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRLR)

private def cover5LLRRRRRRRLRRLRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.witness (-17 / 24) true))
        (Tree.witness (48 / 11) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.witness (-137 / 192) true)
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.witness (-67 / 96) true)))))

private theorem cover5LLRRRRRRRLRRLRRLLRLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRLLRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRRR)


private theorem cover5LLRRRRRRRLRRLRRLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLRR)


private theorem cover5LLRRRRRRRLRRLRRLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRLLRLR)

public theorem cover5LLRRRRRRRLRRLRRLLRL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLRRLLRL

end CFM.Six.PhaseCover
