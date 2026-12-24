module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 192) false)
                    (Tree.split
                      (Tree.witness (-192 / 179) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (96 / 79) false))
                        (Tree.witness (-13 / 192) false))))
                  (Tree.split
                    (Tree.witness (-1 / 16) false)
                    (Tree.witness (-192 / 187) true))))
              (Tree.witness (-1 / 12) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 96) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1 / 2) true)
                              (Tree.split
                                (Tree.witness (-5 / 96) false)
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (-1) true)
                                    (Tree.witness (-49 / 96) true))
                                  (Tree.witness (-1 / 12) false))))
                            (Tree.witness (-5 / 64) false)))
                        (Tree.witness (-3 / 32) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (64 / 55) false))
                        (Tree.witness (-5 / 64) false))
                      (Tree.witness (-24 / 23) true)))
                  (Tree.witness (-1 / 16) false)))
              (Tree.witness (-3 / 32) false))))
        (Tree.witness (-1 / 16) false)))
    (Tree.witness (-1 / 12) false))

private theorem cover2RRLRLRLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover2RRLRLRLLTree (by decide +kernel)

private def cover2RRLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 96) false)
        (Tree.witness (-1) true))
      (Tree.witness (-1) true))
    (Tree.witness (-1) true))

private theorem cover2RRLRLRLRLL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover2RRLRLRLRLLTree (by decide +kernel)

private def cover2RRLRLRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-13 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 96) false)
                (Tree.witness (-13 / 24) true))
              (Tree.witness (-95 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 96) false)
                (Tree.witness (-13 / 24) true))
              (Tree.witness (-13 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 12) false)
                (Tree.witness (-95 / 192) true))
              (Tree.witness (-3 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-35 / 64) true)
                    (Tree.split
                      (Tree.witness (-101 / 192) true)
                      (Tree.witness (-1) true)))
                  (Tree.witness (192 / 23) false)))
              (Tree.witness (-1 / 12) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 96) false)
            (Tree.witness (192 / 25) false))
          (Tree.witness (-7 / 96) false))))
    (Tree.witness (-3 / 32) false))

private theorem cover2RRLRLRLRLRLLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2RRLRLRLRLRLLLTree (by decide +kernel)

private def cover2RRLRLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 96) true)
                (Tree.witness (8) false))
              (Tree.split
                (Tree.witness (-13 / 192) false)
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (96 / 13) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (64 / 9) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 9) true)
                    (Tree.witness (-1) true))
                  (Tree.witness (48 / 7) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 13) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true)))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-101 / 192) true)
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))
                  (Tree.witness (-7 / 96) false))))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 13) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (96 / 13) false))))
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.witness (-5 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 12) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-97 / 192) true)
                    (Tree.split
                      (Tree.witness (-25 / 48) true)
                      (Tree.witness (-1) true)))
                  (Tree.split
                    (Tree.witness (32 / 5) false)
                    (Tree.witness (-7 / 96) false))))
              (Tree.witness (-3 / 32) false)))
          (Tree.split
            (Tree.witness (-19 / 192) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-5 / 48) false))))
        (Tree.witness (-5 / 64) false))))

private theorem cover2RRLRLRLRLRLLR : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2RRLRLRLRLRLLRTree (by decide +kernel)


private theorem cover2RRLRLRLRLRLL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLRLRLRLLL) (hr.symm ▸ cover2RRLRLRLRLRLLR)

private def cover2RRLRLRLRLRLRTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-95 / 192) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1) true)
                            (Tree.witness (-53 / 96) true))
                          (Tree.witness (-47 / 96) true)))
                      (Tree.witness (-96 / 95) true))
                    (Tree.witness (-7 / 96) false)))
                (Tree.witness (-3 / 32) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-17 / 192) false)))
            (Tree.witness (-192 / 191) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 32) false)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))))
      (Tree.witness (-19 / 192) false))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 48) false)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-5 / 48) false)))))

private theorem cover2RRLRLRLRLRLR : Exterior true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2RRLRLRLRLRLRTree (by decide +kernel)


private theorem cover2RRLRLRLRLRL : Exterior true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLRLRLRLL) (hr.symm ▸ cover2RRLRLRLRLRLR)

private def cover2RRLRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 25) false)
              (Tree.witness (-1) true))
            (Tree.witness (192 / 25) false)))
        (Tree.witness (-3 / 32) false)))
    (Tree.witness (-192 / 175) true))

private theorem cover2RRLRLRLRLRR : Exterior true false true (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover2RRLRLRLRLRRTree (by decide +kernel)


private theorem cover2RRLRLRLRLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLRLRLRLRL) (hr.symm ▸ cover2RRLRLRLRLRR)


private theorem cover2RRLRLRLRL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLRLRLRLL) (hr.symm ▸ cover2RRLRLRLRLR)

private def cover2RRLRLRLRRTree : Tree :=
  (Tree.witness (-5 / 64) false)

private theorem cover2RRLRLRLRR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2RRLRLRLRRTree (by decide +kernel)


private theorem cover2RRLRLRLR : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLRLRLRL) (hr.symm ▸ cover2RRLRLRLRR)


private theorem cover2RRLRLRL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLRLRLL) (hr.symm ▸ cover2RRLRLRLR)

private def cover2RRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 179) true)
      (Tree.witness (-13 / 192) false))
    (Tree.split
      (Tree.witness (-192 / 185) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 192) false)
            (Tree.witness (-32 / 29) true))
          (Tree.witness (-5 / 48) false)))))

private theorem cover2RRLRLRR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover2RRLRLRRTree (by decide +kernel)


private theorem cover2RRLRLR : Exterior true false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RRLRLRL) (hr.symm ▸ cover2RRLRLRR)

public theorem cover2RRLRLR_checked : Exterior true false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover2RRLRLR
private def cover5LLRRRRRLLLRLRRLLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 31) true)
          (Tree.split
            (Tree.witness (6) true)
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.witness (64 / 11) true))))
        (Tree.witness (192 / 31) true))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.witness (-53 / 96) true))
        (Tree.witness (64 / 11) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRLLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 96) true)
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 27) true)
                (Tree.witness (-55 / 96) true))
              (Tree.witness (-37 / 64) true))))
        (Tree.witness (-19 / 32) true))
      (Tree.witness (-19 / 32) true))
    (Tree.witness (-19 / 32) true))

private theorem cover5LLRRRRRLLLRLRRLLLRLLLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 16)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.witness (64 / 11) true))
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.witness (96 / 17) true)))
          (Tree.witness (96 / 17) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-12 / 5) true)
          (Tree.split
            (Tree.witness (-192 / 79) true)
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.witness (64 / 11) true))))
        (Tree.witness (-192 / 79) true)))
    (Tree.split
      (Tree.witness (6) true)
      (Tree.split
        (Tree.witness (64 / 11) true)
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.witness (96 / 17) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRLLLLLRRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.witness (-37 / 64) true))
              (Tree.witness (-109 / 192) true))
            (Tree.witness (-55 / 96) true))
          (Tree.witness (96 / 17) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.split
                    (Tree.witness (-109 / 192) true)
                    (Tree.witness (96 / 17) true)))
                (Tree.witness (-12 / 5) true))
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.witness (-113 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (-113 / 192) true))
              (Tree.witness (-113 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.witness (-192 / 79) true)))
              (Tree.witness (64 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 16) true)
                    (Tree.witness (96 / 17) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 79) true)
                      (Tree.witness (-55 / 96) true))
                    (Tree.split
                      (Tree.witness (192 / 35) true)
                      (Tree.split
                        (Tree.witness (-192 / 79) true)
                        (Tree.witness (96 / 17) true))))))
              (Tree.witness (96 / 17) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.witness (-9 / 16) true))
            (Tree.witness (-109 / 192) true)))
        (Tree.split
          (Tree.witness (-113 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-37 / 64) true)))
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.witness (-37 / 64) true))))))
    (Tree.split
      (Tree.witness (96 / 17) true)
      (Tree.witness (-55 / 96) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRLLLLLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLLLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLLLLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRLLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLLLLR)

private def cover5LLRRRRRLLLRLRRLLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-107 / 192) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 27) true)
          (Tree.witness (-55 / 96) true))
        (Tree.witness (-7 / 12) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLLLR)

private def cover5LLRRRRRLLLRLRRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (6) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (96 / 17) true)))
    (Tree.witness (-19 / 32) true))

private theorem cover5LLRRRRRLLLRLRRLLLRLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLLR)

private def cover5LLRRRRRLLLRLRRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-103 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (64 / 11) true)
                          (Tree.witness (-9 / 16) true))
                        (Tree.witness (64 / 11) true))
                      (Tree.witness (-53 / 96) true)))
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 35) true)
                            (Tree.witness (31 / 192) false))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-113 / 192) true)
                              (Tree.split
                                (Tree.witness (192 / 35) true)
                                (Tree.witness (-55 / 96) true)))
                            (Tree.split
                              (Tree.witness (-7 / 12) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (11 / 64) false)
                                  (Tree.witness (192 / 35) true))
                                (Tree.witness (31 / 192) false)))))
                        (Tree.split
                          (Tree.witness (96 / 17) true)
                          (Tree.witness (-55 / 96) true)))
                      (Tree.witness (1 / 6) false))))
                (Tree.witness (-7 / 12) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 35) true)))
                (Tree.witness (-29 / 48) true)))
            (Tree.witness (-55 / 96) true))))
      (Tree.witness (-115 / 192) true))
    (Tree.witness (-19 / 32) true))

private theorem cover5LLRRRRRLLLRLRRLLLRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLLR)

private def cover5LLRRRRRLLLRLRRLLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 17) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 79) true)
                  (Tree.split
                    (Tree.witness (-12 / 5) true)
                    (Tree.witness (96 / 17) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (64 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 35) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (96 / 17) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 79) true)
                    (Tree.witness (192 / 35) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (16 / 3) true)
                        (Tree.witness (-32 / 13) true))
                      (Tree.witness (-192 / 79) true))
                    (Tree.split
                      (Tree.witness (192 / 35) true)
                      (Tree.split
                        (Tree.witness (192 / 35) true)
                        (Tree.split
                          (Tree.witness (-55 / 96) true)
                          (Tree.witness (16 / 3) true))))))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (96 / 17) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.witness (6) true)
            (Tree.witness (-13 / 24) true)))
        (Tree.witness (-23 / 48) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.split
                    (Tree.witness (-192 / 79) true)
                    (Tree.witness (96 / 17) true)))
                (Tree.witness (192 / 35) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.witness (-31 / 96) true))
              (Tree.witness (-32 / 13) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 79) true)
                  (Tree.witness (-9 / 16) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 77) true))
            (Tree.witness (-192 / 79) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.witness (-21 / 64) true))
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.split
                  (Tree.witness (192 / 35) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-53 / 96) true))
                    (Tree.witness (192 / 35) true)))))
            (Tree.witness (-107 / 192) true))))
      (Tree.witness (-21 / 64) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRLLR)

private def cover5LLRRRRRLLLRLRRLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (6) true)
    (Tree.split
      (Tree.witness (-29 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 35) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.witness (-113 / 192) true))
            (Tree.witness (-7 / 12) true)))
        (Tree.witness (192 / 35) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRLR)

private def cover5LLRRRRRLLLRLRRLLLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.witness (64 / 11) true))
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.witness (-109 / 192) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRLLLRLRRLLLRLRRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 35) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 35) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (1 / 6) false)))
                      (Tree.witness (192 / 35) true)))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (96 / 17) true))
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-107 / 192) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 35) true)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (-107 / 192) true))
            (Tree.witness (16 / 3) true))
          (Tree.witness (-53 / 96) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-9 / 16) true))
                    (Tree.witness (-109 / 192) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 13) true)
                    (Tree.split
                      (Tree.witness (-192 / 79) true)
                      (Tree.witness (-55 / 96) true)))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-32 / 13) true))
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.witness (-9 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-109 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-37 / 64) true))))
              (Tree.witness (-113 / 192) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRLRRLLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRLRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRLRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 17) true)
    (Tree.split
      (Tree.witness (192 / 35) true)
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.witness (-7 / 12) true))
        (Tree.witness (192 / 35) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRLRRLLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRLRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLRRLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRLLRLLR)

private def cover5LLRRRRRLLLRLRRLLLRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (96 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-55 / 96) true))
              (Tree.witness (-109 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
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
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-9 / 16) true)
          (Tree.witness (-19 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 17) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (192 / 35) true)))
      (Tree.split
        (Tree.witness (-107 / 192) true)
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-37 / 64) true))
              (Tree.witness (-109 / 192) true))
            (Tree.witness (-55 / 96) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRLRRLLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLRRLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRLRRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLLLRLRRLLLRLRRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRLRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (5 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (5 / 16), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRLLR)

private def cover5LLRRRRRLLLRLRRLLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-31 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.witness (-59 / 192) true)))
            (Tree.witness (-109 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 3) true)
                      (Tree.witness (-37 / 64) true))
                    (Tree.witness (-55 / 96) true))
                  (Tree.witness (-37 / 64) true))))
            (Tree.witness (-19 / 32) true)))
        (Tree.witness (-107 / 192) true))
      (Tree.witness (-67 / 192) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRLR)

private def cover5LLRRRRRLLLRLRRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (16 / 3) true)
    (Tree.split
      (Tree.witness (-17 / 32) true)
      (Tree.split
        (Tree.witness (-113 / 192) true)
        (Tree.split
          (Tree.witness (192 / 37) true)
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.witness (-55 / 96) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRLR)

public theorem cover5LLRRRRRLLLRLRRLLLRL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLLTree : Tree :=
  (Tree.split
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
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLLTree : Tree :=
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 38852541) false))))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRLTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 38852541) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))))))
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 18699419) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLLTree : Tree :=
  (Tree.split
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
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRLTree : Tree :=
  (Tree.split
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
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-25 / 96) true))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false)))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (15679283 / 100000000) false))))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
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
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false))))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (261 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (261 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (261 / 512), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (261 / 512), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (261 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (261 / 512), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLRTree : Tree :=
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
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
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
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true)))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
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
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (15679283 / 100000000) false))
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (15679283 / 100000000) false)
                                  (Tree.witness (25000000 / 5300587) true))
                                (Tree.witness (15679283 / 100000000) false))
                              (Tree.witness (-50000000 / 38852541) false))))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLLRTree : Tree :=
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLLTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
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
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))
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
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-192 / 149) false)))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false)))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRLL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 149) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-192 / 149) false))))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-192 / 149) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRLTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))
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
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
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
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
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
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-393 / 1024), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-393 / 1024), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false))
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
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-50000000 / 38852541) false))
                            (Tree.witness (25000000 / 5300587) true))))
                      (Tree.witness (-192 / 149) false))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-192 / 149) false)))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRLL
private def cover7LLRLRRRRLRRRRLLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 67) false)
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-192 / 133) false)))))
      (Tree.split
        (Tree.witness (17 / 192) false)
        (Tree.witness (-5 / 16) true)))
    (Tree.witness (-64 / 45) false))

private theorem cover7LLRLRRRRLRRRRLLRLLRLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLRLLRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 45) false)
    (Tree.witness (-71 / 96) true))

private theorem cover7LLRLRRRRLRRRRLLRLLRLLRLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 cover7LLRLRRRRLRRRRLLRLLRLLRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 45) false)
            (Tree.witness (-5 / 16) true))
          (Tree.witness (-192 / 131) false))
        (Tree.witness (-64 / 45) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 133) false)
            (Tree.split
              (Tree.witness (-16 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-16 / 11) false)
                      (Tree.witness (-5 / 16) true))
                    (Tree.witness (-19 / 64) true))
                  (Tree.witness (-192 / 133) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 65) false)
                    (Tree.split
                      (Tree.witness (-139 / 192) true)
                      (Tree.witness (3 / 2) false)))
                  (Tree.witness (-16 / 11) false)))))
          (Tree.split
            (Tree.witness (-192 / 133) false)
            (Tree.split
              (Tree.witness (-192 / 133) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-192 / 133) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 131) false)
                      (Tree.witness (64 / 43) false))
                    (Tree.split
                      (Tree.witness (19 / 192) false)
                      (Tree.witness (-29 / 96) true)))
                  (Tree.witness (-192 / 133) false))))))
        (Tree.witness (-96 / 67) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (3 / 32) false)))
          (Tree.witness (3 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-47 / 64) true)
            (Tree.split
              (Tree.witness (-96 / 67) false)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-71 / 96) true))))
          (Tree.witness (-192 / 131) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-143 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-35 / 48) true)
                      (Tree.witness (-59 / 192) true))
                    (Tree.split
                      (Tree.witness (-35 / 48) true)
                      (Tree.witness (-5 / 16) true)))
                  (Tree.witness (-23 / 32) true))
                (Tree.witness (-47 / 64) true))
              (Tree.witness (-47 / 64) true)))
          (Tree.split
            (Tree.witness (-143 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.split
                  (Tree.witness (19 / 192) false)
                  (Tree.witness (-143 / 192) true)))
              (Tree.witness (-35 / 48) true))))
        (Tree.witness (-47 / 64) true))))

private theorem cover7LLRLRRRRLRRRRLLRLLRLLRLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 cover7LLRLRRRRLRRRRLLRLLRLLRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLRLLRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRLLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRLLRLLR)

private def cover7LLRLRRRRLRRRRLLRLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (19 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-16 / 11) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.split
                (Tree.witness (-192 / 133) false)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-192 / 133) false)))))
            (Tree.witness (19 / 192) false))
          (Tree.witness (-96 / 67) false)))
      (Tree.witness (19 / 192) false)))

private theorem cover7LLRLRRRRLRRRRLLRLLRLLRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLRLLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLRLLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRLLRLR)

private def cover7LLRLRRRRLRRRRLLRLLRLLRRTree : Tree :=
  (Tree.witness (-96 / 67) false)

private theorem cover7LLRLRRRRLRRRRLLRLLRLLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRRLLRLLRLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLRLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRLLRR)


private theorem cover7LLRLRRRRLRRRRLLRLLRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRLLR)

private def cover7LLRLRRRRLRRRRLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (17 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-143 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 192) false)
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-23 / 32) true)))
        (Tree.witness (5 / 64) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 192) false)
              (Tree.witness (-145 / 192) true))
            (Tree.witness (-145 / 192) true)))
        (Tree.witness (5 / 64) false))
      (Tree.witness (-145 / 192) true)))

private theorem cover7LLRLRRRRLRRRRLLRLLRLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRLLRLLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRLR)

private def cover7LLRLRRRRLRRRRLLRLLRRLLTree : Tree :=
  (Tree.witness (-1 / 3) true)

private theorem cover7LLRLRRRRLRRRRLLRLLRRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLRLLRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-21 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 127) false)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (3 / 2) false)))
          (Tree.witness (-21 / 64) true))
        (Tree.witness (-29 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 11) false)
          (Tree.witness (-5 / 16) true))
        (Tree.split
          (Tree.witness (-16 / 11) false)
          (Tree.witness (-31 / 96) true)))))

private theorem cover7LLRLRRRRLRRRRLLRLLRRLRLLLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 cover7LLRLRRRRLRRRRLLRLLRRLRLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLRRLRLLLRLTree : Tree :=
  (Tree.witness (-61 / 192) true)

private theorem cover7LLRLRRRRLRRRRLLRLLRRLRLLLRL : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLRLLRRLRLLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLRRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (64 / 43) false)
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.witness (-5 / 16) true)))))
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (-5 / 16) true)))
            (Tree.witness (-47 / 64) true))))
      (Tree.witness (-31 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-71 / 96) true))
                  (Tree.witness (-71 / 96) true))
                (Tree.witness (-61 / 192) true))
              (Tree.witness (-29 / 96) true))))
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.witness (-139 / 192) true))))
      (Tree.witness (-31 / 96) true)))

private theorem cover7LLRLRRRRLRRRRLLRLLRRLRLLLRRL : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (25 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (25 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 3 cover7LLRLRRRRLRRRRLLRLLRRLRLLLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLRRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.witness (-31 / 96) true))
              (Tree.witness (-5 / 16) true))
            (Tree.witness (-192 / 133) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (-47 / 64) true))))
            (Tree.witness (-47 / 64) true)))
        (Tree.witness (-139 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.witness (192 / 131) false))
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 131) false)
              (Tree.witness (-61 / 192) true))
            (Tree.witness (-137 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (-5 / 16) true)))
            (Tree.witness (-47 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.witness (-47 / 64) true))
          (Tree.witness (-143 / 192) true)))
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (-21 / 64) true))
              (Tree.witness (-61 / 192) true)))))))

private theorem cover7LLRLRRRRLRRRRLLRLLRRLRLLLRRR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (25 / 32), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (25 / 32), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 3 cover7LLRLRRRRLRRRRLLRLLRRLRLLLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLRRLRLLLRR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 = (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (25 / 32), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 = (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (25 / 32), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRLLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRLLLRRR)


private theorem cover7LLRLRRRRLRRRRLLRLLRRLRLLLR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRLLLRR)


private theorem cover7LLRLRRRRLRRRRLLRLLRRLRLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRLLLR)

private def cover7LLRLRRRRLRRRRLLRLLRRLRLLRTree : Tree :=
  (Tree.witness (-65 / 192) true)

private theorem cover7LLRLRRRRLRRRRLLRLLRRLRLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) 0 cover7LLRLRRRRLRRRRLLRLLRRLRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLRRLRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRLLR)

private def cover7LLRLRRRRLRRRRLLRLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-5 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 11) false)
              (Tree.witness (-31 / 96) true))
            (Tree.witness (-59 / 192) true))))
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-16 / 11) false)))
                (Tree.witness (3 / 32) false))
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (-31 / 96) true))))))
    (Tree.witness (-65 / 192) true))

private theorem cover7LLRLRRRRLRRRRLLRLLRRLRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLRRLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLRRLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRLR)

private def cover7LLRLRRRRLRRRRLLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 133) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 133) false)
                (Tree.witness (-65 / 192) true))
              (Tree.witness (-29 / 96) true))
            (Tree.witness (-96 / 67) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 48) true)
                (Tree.split
                  (Tree.witness (-192 / 131) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 96) true)
                      (Tree.witness (-35 / 48) true))
                    (Tree.witness (-71 / 96) true))))
              (Tree.split
                (Tree.witness (-16 / 11) false)
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.witness (-47 / 64) true)))))
            (Tree.witness (-192 / 133) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.witness (-16 / 11) false)))
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 65) false)
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.witness (-192 / 131) false)
                (Tree.witness (-67 / 192) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 133) false)
        (Tree.split
          (Tree.witness (-192 / 131) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 11) false)
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (-143 / 192) true)))))
              (Tree.witness (-96 / 65) false))
            (Tree.witness (-192 / 133) false))))
      (Tree.witness (-31 / 96) true)))

private theorem cover7LLRLRRRRLRRRRLLRLLRRLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRRLLRLLRRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLRRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLRR)


private theorem cover7LLRLRRRRLRRRRLLRLLRRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRLR)

private def cover7LLRLRRRRLRRRRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 3) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.witness (1 / 12) false)))))
        (Tree.witness (-35 / 96) true))
      (Tree.witness (-5 / 16) true)))

private theorem cover7LLRLRRRRLRRRRLLRLLRRRL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLRLLRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (-65 / 192) true))
              (Tree.witness (-5 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.witness (-47 / 64) true))
                    (Tree.witness (-143 / 192) true))
                  (Tree.witness (-143 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.split
                      (Tree.witness (-31 / 96) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-71 / 96) true)
                          (Tree.witness (-1 / 3) true))
                        (Tree.witness (-61 / 192) true))))
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (-35 / 48) true))))
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (-5 / 16) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.witness (-47 / 64) true))
                  (Tree.witness (-47 / 64) true)))
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (-139 / 192) true))
                  (Tree.witness (-35 / 48) true))))))
        (Tree.split
          (Tree.witness (17 / 192) false)
          (Tree.split
            (Tree.witness (1 / 12) false)
            (Tree.witness (-145 / 192) true))))
      (Tree.split
        (Tree.witness (-1 / 3) true)
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (-143 / 192) true))
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (-67 / 192) true)))))))
    (Tree.split
      (Tree.witness (3 / 32) false)
      (Tree.witness (-31 / 96) true)))

private theorem cover7LLRLRRRRLRRRRLLRLLRRRRL : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRRLLRLLRRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (-1 / 3) true)))
          (Tree.split
            (Tree.witness (-139 / 192) true)
            (Tree.split
              (Tree.witness (-3 / 4) true)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.witness (-71 / 96) true)))))
        (Tree.witness (-47 / 64) true))
      (Tree.witness (-71 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-67 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (-23 / 32) true))
                (Tree.witness (-139 / 192) true))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (-143 / 192) true)))
              (Tree.witness (-67 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.witness (-11 / 32) true)))))
      (Tree.split
        (Tree.witness (-65 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 4) true)
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.witness (-3 / 4) true)
              (Tree.witness (-11 / 32) true)))
          (Tree.witness (-71 / 96) true)))))

private theorem cover7LLRLRRRRLRRRRLLRLLRRRRRL : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLRRRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.witness (-96 / 65) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-139 / 192) true)
            (Tree.witness (1 / 12) false))
          (Tree.witness (-145 / 192) true)))
      (Tree.witness (5 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-67 / 192) true)
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-143 / 192) true))
                (Tree.witness (-3 / 4) true))
              (Tree.witness (-11 / 32) true))
            (Tree.witness (-5 / 16) true))))
      (Tree.split
        (Tree.witness (-11 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.witness (-11 / 32) true))
            (Tree.witness (-5 / 16) true))
          (Tree.split
            (Tree.witness (-47 / 64) true)
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.witness (-65 / 192) true)))))))

private theorem cover7LLRLRRRRLRRRRLLRLLRRRRRR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLRRRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLRRRRR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRRRRR)


private theorem cover7LLRLRRRRLRRRRLLRLLRRRR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRRRR)


private theorem cover7LLRLRRRRLRRRRLLRLLRRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRRR)


private theorem cover7LLRLRRRRLRRRRLLRLLRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRRR)


private theorem cover7LLRLRRRRLRRRRLLRLLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLRR)

public theorem cover7LLRLRRRRLRRRRLLRLLR_checked : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRRLLRLLR

end CFM.Six.PhaseCover
