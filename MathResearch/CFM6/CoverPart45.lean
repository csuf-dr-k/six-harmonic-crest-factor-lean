module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 25) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 2) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-4) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-25 / 32) true)))
      (Tree.split
        (Tree.witness (-96 / 25) true)
        (Tree.witness (-49 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-25 / 48) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-192 / 47) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-19 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.witness (96 / 5) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-96 / 23) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover2RLLLLLRRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover2RLLLLLRRLTree (by decide +kernel)

private def cover2RLLLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 15) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 119) false)
          (Tree.split
            (Tree.witness (-64 / 39) false)
            (Tree.split
              (Tree.witness (-96 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-167 / 192) true)
                    (Tree.split
                      (Tree.witness (-48 / 29) false)
                      (Tree.witness (-161 / 192) true)))
                  (Tree.split
                    (Tree.witness (-167 / 192) true)
                    (Tree.split
                      (Tree.witness (-48 / 29) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-83 / 192) true)
                          (Tree.witness (-169 / 192) true))
                        (Tree.witness (-57 / 64) true)))))
                (Tree.witness (-167 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 39) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 115) false)
                  (Tree.witness (1 / 96) false))
                (Tree.witness (-64 / 39) false))
              (Tree.witness (-12 / 7) false)))
          (Tree.split
            (Tree.witness (-192 / 109) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 11) true)
                  (Tree.witness (-13 / 32) true))
                (Tree.witness (-96 / 55) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 9) false)
                  (Tree.split
                    (Tree.witness (1 / 192) false)
                    (Tree.witness (-77 / 192) true)))
                (Tree.witness (-192 / 113) false))))))
      (Tree.witness (-192 / 115) false)))

private theorem cover2RLLLLLRRRLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover2RLLLLLRRRLLTree (by decide +kernel)

private def cover2RLLLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 17) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 17) true)
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.witness (-192 / 49) true)))
            (Tree.split
              (Tree.witness (-64 / 17) true)
              (Tree.split
                (Tree.witness (0) false)
                (Tree.witness (-89 / 96) true))))
          (Tree.witness (-64 / 15) true)))
      (Tree.witness (-192 / 47) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-57 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 23) true)
              (Tree.witness (-167 / 192) true))
            (Tree.split
              (Tree.witness (-96 / 23) true)
              (Tree.witness (-29 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.witness (-181 / 192) true))
              (Tree.witness (-23 / 24) true))
            (Tree.witness (-181 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 11) true)
                      (Tree.witness (1 / 192) false))
                    (Tree.witness (-192 / 43) true))
                  (Tree.witness (0) false))
                (Tree.witness (-192 / 43) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 16) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-11 / 12) true)
                              (Tree.witness (-11 / 24) true))
                            (Tree.witness (-41 / 96) true))
                          (Tree.witness (-175 / 192) true))
                        (Tree.witness (-89 / 96) true))
                      (Tree.witness (-29 / 32) true)))
                  (Tree.witness (-1 / 64) false))
                (Tree.witness (-179 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.witness (-192 / 43) true))
              (Tree.split
                (Tree.witness (-1 / 64) false)
                (Tree.witness (-47 / 48) true))))))
      (Tree.witness (-29 / 32) true)))

private theorem cover2RLLLLLRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover2RLLLLLRRRLRTree (by decide +kernel)


private theorem cover2RLLLLLRRRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLLRRRLL) (hr.symm ▸ cover2RLLLLLRRRLR)

private def cover2RLLLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 12) true)
      (Tree.witness (-24 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.witness (-192 / 113) false))))
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-192 / 113) false)
                    (Tree.witness (-19 / 32) true))))))
          (Tree.witness (-55 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.witness (-16 / 9) false)))
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 37) false)
                    (Tree.witness (-101 / 192) true))
                  (Tree.split
                    (Tree.witness (-16 / 9) false)
                    (Tree.witness (-49 / 96) true))))))
          (Tree.witness (-103 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 29) false)
            (Tree.split
              (Tree.witness (-64 / 15) true)
              (Tree.witness (-137 / 192) true)))
          (Tree.witness (-17 / 32) true))
        (Tree.split
          (Tree.witness (-96 / 53) false)
          (Tree.split
            (Tree.witness (-16 / 3) true)
            (Tree.split
              (Tree.witness (-96 / 19) true)
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (-192 / 103) false))))))))

private theorem cover2RLLLLLRRRRL : Exterior true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover2RLLLLLRRRRLTree (by decide +kernel)

private def cover2RLLLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 17) false)
      (Tree.split
        (Tree.witness (-24 / 5) true)
        (Tree.witness (-47 / 96) true)))
    (Tree.witness (-64 / 13) true))

private theorem cover2RLLLLLRRRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover2RLLLLLRRRRRLTree (by decide +kernel)

private def cover2RLLLLLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.witness (-192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.witness (-167 / 192) true)))
              (Tree.witness (-55 / 96) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.witness (96 / 7) false)
        (Tree.split
          (Tree.witness (12) false)
          (Tree.witness (-73 / 96) true))))
    (Tree.witness (-7 / 12) true))

private theorem cover2RLLLLLRRRRRRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover2RLLLLLRRRRRRLLTree (by decide +kernel)

private def cover2RLLLLLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-89 / 192) true)
          (Tree.witness (-24 / 5) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.split
                    (Tree.witness (-43 / 96) true)
                    (Tree.witness (-11 / 12) true))))
              (Tree.witness (-101 / 192) true))
            (Tree.witness (-83 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 107) false)
                (Tree.witness (-57 / 64) true))
              (Tree.witness (-23 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 103) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-41 / 96) true)
                    (Tree.witness (-179 / 192) true))
                  (Tree.witness (-61 / 64) true)))
              (Tree.witness (-23 / 48) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 7) false)
            (Tree.witness (-27 / 64) true))
          (Tree.witness (-24 / 5) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 3) false)
                  (Tree.split
                    (Tree.witness (-1 / 64) false)
                    (Tree.witness (-91 / 96) true)))
                (Tree.witness (12) false))
              (Tree.witness (-91 / 192) true))
            (Tree.split
              (Tree.witness (-1 / 32) false)
              (Tree.witness (-91 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 16) true)
              (Tree.witness (64 / 7) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 48) false)
                    (Tree.witness (-47 / 48) true))
                  (Tree.witness (-63 / 64) true))
                (Tree.witness (-31 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.split
                      (Tree.witness (-181 / 192) true)
                      (Tree.split
                        (Tree.witness (-95 / 96) true)
                        (Tree.witness (-49 / 96) true)))))
                (Tree.witness (64 / 7) false)))))))
    (Tree.witness (-101 / 192) true))

private theorem cover2RLLLLLRRRRRRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 cover2RLLLLLRRRRRRLRTree (by decide +kernel)


private theorem cover2RLLLLLRRRRRRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLLRRRRRRLL) (hr.symm ▸ cover2RLLLLLRRRRRRLR)

private def cover2RLLLLLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 15) true)
          (Tree.witness (-167 / 192) true))
        (Tree.witness (-17 / 24) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 37) true)
        (Tree.witness (-192 / 37) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 37) true)
          (Tree.split
            (Tree.witness (-101 / 192) true)
            (Tree.witness (-192 / 35) true)))
        (Tree.split
          (Tree.witness (-192 / 37) true)
          (Tree.split
            (Tree.witness (192 / 25) false)
            (Tree.witness (-96 / 17) true))))))

private theorem cover2RLLLLLRRRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover2RLLLLLRRRRRRRTree (by decide +kernel)


private theorem cover2RLLLLLRRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLLLLLRRRRRRL) (hr.symm ▸ cover2RLLLLLRRRRRRR)


private theorem cover2RLLLLLRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLLLLLRRRRRL) (hr.symm ▸ cover2RLLLLLRRRRRR)


private theorem cover2RLLLLLRRRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RLLLLLRRRRL) (hr.symm ▸ cover2RLLLLLRRRRR)


private theorem cover2RLLLLLRRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLLLLLRRRL) (hr.symm ▸ cover2RLLLLLRRRR)


private theorem cover2RLLLLLRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLLLLLRRL) (hr.symm ▸ cover2RLLLLLRRR)

public theorem cover2RLLLLLRR_checked : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := cover2RLLLLLRR
private def cover5LLRRRRRLRLRLRLLLLRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (31 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (-96 / 77) false))
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (11 / 64) false))))
            (Tree.witness (31 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 51) false)
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (192 / 37) true)))
                    (Tree.witness (192 / 37) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (96 / 19) true))))
              (Tree.witness (192 / 37) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.split
                      (Tree.witness (-96 / 37) true)
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (192 / 37) true))))
                  (Tree.witness (1 / 6) false)))
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.witness (11 / 64) false))))
            (Tree.witness (31 / 192) false)))))
    (Tree.split
      (Tree.witness (16 / 3) true)
      (Tree.split
        (Tree.witness (16 / 3) true)
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (192 / 37) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRLLLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRLLLRTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (96 / 19) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (96 / 19) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (192 / 37) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRLLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-1 / 4) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 19) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.witness (64 / 13) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (31 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 96) true)
                (Tree.witness (31 / 192) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-47 / 192) true)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (25000000 / 5300587) true)))))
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
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRLRL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRLRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 73) true)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLLTree : Tree :=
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (24 / 5) true))
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.witness (-192 / 73) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))))))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-192 / 73) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 5) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-115 / 192) true)))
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
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-29 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-115 / 192) true))
      (Tree.witness (-29 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-29 / 48) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-8 / 3) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-29 / 48) true))))
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLRRTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-8 / 3) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-115 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-115 / 192) true))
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
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLRTree : Tree :=
  (Tree.witness (-8 / 3) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (65 / 128), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (65 / 128), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (65 / 128), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRLLTree : Tree :=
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
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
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
                    (Tree.witness (-29 / 48) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (69 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (69 / 128), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 149) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (192 / 41) true))
        (Tree.witness (-192 / 149) false)))
    (Tree.witness (192 / 41) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-192 / 149) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (595 / 1024), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (595 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRLRTree : Tree :=
  (Tree.split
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
            (Tree.witness (-39 / 64) true))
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
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (267 / 1024), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (595 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (595 / 1024), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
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
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRRTree : Tree :=
  (Tree.split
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
              (Tree.witness (192 / 41) true)
              (Tree.witness (-192 / 149) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true)))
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
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))))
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
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLRTree : Tree :=
  (Tree.split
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
              (Tree.witness (-39 / 64) true))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.witness (-192 / 149) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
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
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLLLTree : Tree :=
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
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
            (Tree.witness (-39 / 64) true))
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
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLLRTree : Tree :=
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
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))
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
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-39 / 64) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRRTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (-60607241 / 100000000) true)))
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
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-192 / 149) false)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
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
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (25000000 / 5300587) true)))))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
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
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true)))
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
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (297 / 512), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (297 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-17 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (297 / 512), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (297 / 512), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (297 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (297 / 512), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true)))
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
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLL

end CFM.Six.PhaseCover
