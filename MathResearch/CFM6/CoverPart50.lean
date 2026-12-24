module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLRRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 41) true)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (-96 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 5) true)
                (Tree.witness (-1) true))
              (Tree.witness (-16 / 3) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 5) true)
        (Tree.witness (-1 / 3) true))
      (Tree.split
        (Tree.witness (-24 / 13) false)
        (Tree.witness (-61 / 192) true))))

private theorem cover2RLRRLLLLLLL : Exterior true false true (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2RLRRLLLLLLLTree (by decide +kernel)

private def cover2RLRRLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 15) true)
              (Tree.witness (-1) true))
            (Tree.witness (-192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 15) true)
              (Tree.witness (-1) true))
            (Tree.witness (-192 / 41) true)))
        (Tree.witness (-192 / 43) true))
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
                      (Tree.witness (192 / 29) false)
                      (Tree.split
                        (Tree.witness (-59 / 192) true)
                        (Tree.witness (-1) true))))
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.witness (192 / 25) false)))
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-59 / 192) true)
                        (Tree.witness (-1) true))
                      (Tree.split
                        (Tree.witness (-5 / 16) true)
                        (Tree.witness (-1) true))))
                  (Tree.witness (-64 / 13) true))
                (Tree.witness (-21 / 64) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-29 / 96) true)))))
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (6) false)
              (Tree.split
                (Tree.witness (6) false)
                (Tree.witness (-31 / 96) true)))
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-96 / 19) true)
                (Tree.witness (-1 / 3) true)))))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.witness (-64 / 63) true)))))

private theorem cover2RLRRLLLLLLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RLRRLLLLLLRLTree (by decide +kernel)

private def cover2RLRRLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (-63 / 64) true)
                (Tree.witness (-65 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-47 / 48) true))
                  (Tree.witness (-24 / 5) true))
                (Tree.witness (-1 / 3) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-63 / 64) true)
                  (Tree.witness (-61 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 48) true)
                  (Tree.witness (-96 / 19) true))
                (Tree.witness (-31 / 96) true))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 13) true)
                (Tree.witness (-65 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 5) true)
                (Tree.witness (-71 / 192) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-21 / 64) true)))))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-67 / 192) true))
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true)))))

private theorem cover2RLRRLLLLLLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RLRRLLLLLLRRTree (by decide +kernel)


private theorem cover2RLRRLLLLLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RLRRLLLLLLRL) (hr.symm ▸ cover2RLRRLLLLLLRR)


private theorem cover2RLRRLLLLLL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLRRLLLLLLL) (hr.symm ▸ cover2RLRRLLLLLLR)

private def cover2RLRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 11) true)
        (Tree.split
          (Tree.witness (-192 / 35) true)
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.witness (-32 / 5) true))))
      (Tree.witness (-6) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 37) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.witness (25000000 / 5300587) false))
            (Tree.witness (25000000 / 5300587) false)))
        (Tree.split
          (Tree.witness (-96 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 3) true)
                    (Tree.witness (-23 / 64) true))
                  (Tree.witness (11 / 24) false))
                (Tree.split
                  (Tree.witness (-192 / 31) true)
                  (Tree.split
                    (Tree.witness (-96 / 17) true)
                    (Tree.witness (-23 / 64) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (-64 / 61) true))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.witness (-64 / 61) true))))
            (Tree.witness (25000000 / 5300587) false))))
      (Tree.split
        (Tree.witness (-96 / 17) true)
        (Tree.split
          (Tree.witness (-192 / 35) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 11) true)
                  (Tree.split
                    (Tree.witness (-192 / 35) true)
                    (Tree.witness (-35 / 96) true)))
                (Tree.witness (-32 / 5) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 11) true)
                  (Tree.witness (-24 / 23) true))
                (Tree.split
                  (Tree.witness (-96 / 17) true)
                  (Tree.witness (-48 / 47) true))))
            (Tree.witness (-192 / 31) true))))))

private theorem cover2RLRRLLLLLR : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2RLRRLLLLLRTree (by decide +kernel)


private theorem cover2RLRRLLLLL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLRRLLLLLL) (hr.symm ▸ cover2RLRRLLLLLR)

private def cover2RLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-67 / 192) true)
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-1 / 3) true))
                    (Tree.witness (-1) true))))
              (Tree.witness (-65 / 192) true))
            (Tree.witness (-11 / 32) true)))))
    (Tree.split
      (Tree.witness (-37 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.witness (25000000 / 5300587) false)))
            (Tree.witness (-37 / 96) true)))
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (-25 / 64) true))
            (Tree.witness (-77 / 192) true))))))

private theorem cover2RLRRLLLLR : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2RLRRLLLLRTree (by decide +kernel)


private theorem cover2RLRRLLLL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLRRLLLLL) (hr.symm ▸ cover2RLRRLLLLR)

private def cover2RLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-1) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-192 / 101) false))
            (Tree.witness (-61 / 192) true))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (27 / 64) false)
            (Tree.witness (83 / 192) false))
          (Tree.witness (13 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 23) false)
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.witness (-192 / 29) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 95) false)
              (Tree.witness (23 / 64) false))
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.witness (79 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-192 / 29) true))
            (Tree.split
              (Tree.witness (-16 / 15) true)
              (Tree.split
                (Tree.witness (77 / 192) false)
                (Tree.witness (192 / 41) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (1 / 3) false))
            (Tree.witness (-48 / 43) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-192 / 31) true))
            (Tree.split
              (Tree.witness (-192 / 181) true)
              (Tree.split
                (Tree.witness (-96 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) false)
                    (Tree.witness (-96 / 89) true))
                  (Tree.witness (-64 / 9) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (65 / 192) false)
                  (Tree.witness (-24 / 23) true))
                (Tree.witness (-192 / 191) true)))
            (Tree.witness (-64 / 57) true))))))

private theorem cover2RLRRLLLRL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover2RLRRLLLRLTree (by decide +kernel)

private def cover2RLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 32) true)
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (-1 / 3) true))
            (Tree.witness (-65 / 192) true))
          (Tree.witness (-61 / 192) true))))
    (Tree.split
      (Tree.witness (-3 / 8) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.witness (7 / 16) false))
            (Tree.witness (-3 / 8) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.witness (25 / 64) false))
            (Tree.witness (-3 / 8) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-73 / 192) true)
                        (Tree.witness (25000000 / 5300587) false))
                      (Tree.witness (-13 / 32) true))
                    (Tree.split
                      (Tree.witness (-48 / 43) true)
                      (Tree.witness (-19 / 48) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 13) true)
                      (Tree.witness (-79 / 192) true))
                    (Tree.split
                      (Tree.witness (-48 / 43) true)
                      (Tree.witness (-13 / 32) true))))))
            (Tree.witness (-25 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.witness (-48 / 43) true)))
            (Tree.witness (-25 / 64) true))))))

private theorem cover2RLRRLLLRR : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2RLRRLLLRRTree (by decide +kernel)


private theorem cover2RLRRLLLR : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLRRLLLRL) (hr.symm ▸ cover2RLRRLLLRR)


private theorem cover2RLRRLLL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLRRLLLL) (hr.symm ▸ cover2RLRRLLLR)

private def cover2RLRRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-16 / 9) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 37) false)
                  (Tree.witness (-35 / 96) true))
                (Tree.witness (-16 / 9) false))))
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.witness (-192 / 101) false)))))
      (Tree.witness (-32 / 17) false))
    (Tree.witness (-96 / 53) false))

private theorem cover2RLRRLLRLLLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover2RLRRLLRLLLLTree (by decide +kernel)

private def cover2RLRRLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-63 / 64) true)
        (Tree.witness (-192 / 37) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (-63 / 64) true))
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.split
                      (Tree.witness (-65 / 192) true)
                      (Tree.witness (-191 / 192) true))))
                (Tree.witness (-17 / 48) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-59 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 96) true)
                (Tree.witness (-1 / 192) false))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.witness (-16 / 3) true)
                (Tree.witness (-35 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (-1) true))
                  (Tree.witness (-48 / 25) false))
                (Tree.witness (-37 / 96) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-35 / 96) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 19) true)
                (Tree.witness (-35 / 96) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-6) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-1 / 64) false))
              (Tree.witness (-1) true))))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-65 / 192) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true)))))

private theorem cover2RLRRLLRLLLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RLRRLLRLLLRLTree (by decide +kernel)

private def cover2RLRRLLRLLLRRTree : Tree :=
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
                (Tree.witness (-1 / 192) false))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))))
    (Tree.witness (-1) true))

private theorem cover2RLRRLLRLLLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover2RLRRLLRLLLRRTree (by decide +kernel)


private theorem cover2RLRRLLRLLLR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RLRRLLRLLLRL) (hr.symm ▸ cover2RLRRLLRLLLRR)


private theorem cover2RLRRLLRLLL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLRRLLRLLLL) (hr.symm ▸ cover2RLRRLLRLLLR)

private def cover2RLRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32 / 5) true)
      (Tree.witness (-48 / 23) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-6) true)
        (Tree.split
          (Tree.witness (-64 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 9) true)
              (Tree.split
                (Tree.witness (-192 / 29) true)
                (Tree.witness (-192 / 191) true)))
            (Tree.witness (-32 / 5) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 31) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 95) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 17) true)
                    (Tree.split
                      (Tree.witness (-1 / 32) false)
                      (Tree.witness (-83 / 192) true)))
                  (Tree.witness (-192 / 95) false))
                (Tree.witness (-96 / 47) false)))
            (Tree.split
              (Tree.witness (-96 / 13) true)
              (Tree.split
                (Tree.witness (-32 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-24 / 11) false)
                    (Tree.witness (-43 / 96) true))
                  (Tree.witness (-64 / 31) false))))))
        (Tree.witness (-48 / 23) false))))

private theorem cover2RLRRLLRLLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2RLRRLLRLLRTree (by decide +kernel)


private theorem cover2RLRRLLRLL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLRRLLRLLL) (hr.symm ▸ cover2RLRRLLRLLR)

private def cover2RLRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 3) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (-96 / 53) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.split
                  (Tree.witness (-192 / 107) false)
                  (Tree.witness (-71 / 192) true)))
              (Tree.split
                (Tree.witness (-1 / 48) false)
                (Tree.witness (-24 / 13) false))))
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.witness (-24 / 13) false)))))
        (Tree.split
          (Tree.witness (39 / 64) false)
          (Tree.witness (-5 / 12) true)))
      (Tree.split
        (Tree.witness (-32 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 64) false)
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.witness (109 / 192) false)
                (Tree.witness (-1) true))))
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (-64 / 33) false)))))))

private theorem cover2RLRRLLRLRLL : Exterior true false true (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover2RLRRLLRLRLLTree (by decide +kernel)

private def cover2RLRRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.witness (1 / 96) false))
            (Tree.witness (1 / 192) false))
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-3 / 8) true))
                  (Tree.witness (-37 / 96) true))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.witness (-1 / 48) false))
          (Tree.witness (-79 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-21 / 64) true))
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-71 / 192) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-65 / 192) true)))
              (Tree.witness (1 / 96) false)))
          (Tree.witness (-11 / 32) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-37 / 96) true))
                  (Tree.witness (-19 / 48) true)))
              (Tree.witness (-1 / 64) false))
            (Tree.witness (-1 / 32) false)))
        (Tree.witness (-1 / 32) false))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 96) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.split
                (Tree.witness (-5 / 192) false)
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 192) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))))))

private theorem cover2RLRRLLRLRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover2RLRRLLRLRLRTree (by decide +kernel)


private theorem cover2RLRRLLRLRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RLRRLLRLRLL) (hr.symm ▸ cover2RLRRLLRLRLR)

private def cover2RLRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-13 / 32) true)
      (Tree.split
        (Tree.witness (-5 / 12) true)
        (Tree.split
          (Tree.witness (-96 / 47) false)
          (Tree.witness (-5 / 12) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.witness (-23 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-77 / 192) true))
                    (Tree.witness (-13 / 32) true))
                  (Tree.witness (-96 / 89) true))))
            (Tree.witness (-192 / 25) true))
          (Tree.witness (-79 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (-2) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-77 / 192) true)
                        (Tree.witness (-1) true))
                      (Tree.witness (-41 / 96) true))
                    (Tree.witness (-41 / 96) true)))
                (Tree.split
                  (Tree.witness (-13 / 192) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1 / 16) false)))))
            (Tree.witness (-83 / 192) true))
          (Tree.witness (-7 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-27 / 64) true)))
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (-32 / 15) false)
              (Tree.split
                (Tree.witness (-64 / 7) true)
                (Tree.witness (-32 / 15) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.witness (-64 / 31) false))
              (Tree.split
                (Tree.witness (-37 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-24 / 23) true)
                    (Tree.witness (-5 / 12) true))
                  (Tree.witness (-192 / 191) true))))
            (Tree.witness (-41 / 96) true))))))

private theorem cover2RLRRLLRLRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 cover2RLRRLLRLRRTree (by decide +kernel)


private theorem cover2RLRRLLRLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RLRRLLRLRL) (hr.symm ▸ cover2RLRRLLRLRR)


private theorem cover2RLRRLLRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLRRLLRLL) (hr.symm ▸ cover2RLRRLLRLR)

private def cover2RLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 49) false)
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.witness (-64 / 31) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 23) false)
            (Tree.split
              (Tree.witness (-192 / 191) true)
              (Tree.witness (-96 / 43) false)))
          (Tree.witness (-64 / 59) true))
        (Tree.witness (-64 / 59) true))))

private theorem cover2RLRRLLRRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover2RLRRLLRRLTree (by decide +kernel)

private def cover2RLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 25) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (-48 / 25) false))
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (-1) true)))
              (Tree.witness (-96 / 47) false)))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (-1) true))
              (Tree.witness (-1 / 3) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.witness (-96 / 91) true))))
          (Tree.witness (-24 / 23) true))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-73 / 192) true)
        (Tree.witness (-192 / 91) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.witness (-24 / 23) true))
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 9) true)
                      (Tree.witness (-27 / 64) true))
                    (Tree.witness (-64 / 55) true))
                  (Tree.witness (-96 / 43) false))))
            (Tree.witness (-25 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 185) true)
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.witness (-192 / 175) true)))
            (Tree.witness (-37 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 91) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.witness (-32 / 31) true))
              (Tree.witness (-192 / 85) false)))
          (Tree.split
            (Tree.witness (-96 / 89) true)
            (Tree.split
              (Tree.witness (-32 / 31) true)
              (Tree.witness (-96 / 43) false)))))))

private theorem cover2RLRRLLRRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover2RLRRLLRRRTree (by decide +kernel)


private theorem cover2RLRRLLRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RLRRLLRRL) (hr.symm ▸ cover2RLRRLLRRR)


private theorem cover2RLRRLLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLRRLLRL) (hr.symm ▸ cover2RLRRLLRR)


private theorem cover2RLRRLL : Exterior true false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLRRLLL) (hr.symm ▸ cover2RLRRLLR)

public theorem cover2RLRRLL_checked : Exterior true false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := cover2RLRRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRRTree : Tree :=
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-50000000 / 38852541) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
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
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRR_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                      (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-192 / 149) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-192 / 149) false))
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-192 / 149) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (597 / 1024), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (597 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (597 / 1024), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (597 / 1024), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (597 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (597 / 1024), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLRTree : Tree :=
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
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (192 / 41) true)))))
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.witness (-192 / 149) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-50000000 / 38852541) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (5 / 32) false))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-192 / 149) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-192 / 149) false)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (5 / 32) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (192 / 41) true))))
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
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-192 / 149) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.witness (-192 / 149) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLRL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-39 / 64) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-192 / 149) false)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 149) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRLTree : Tree :=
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
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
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
                  (Tree.witness (-192 / 149) false)))))
          (Tree.witness (-1638027 / 6250000) true))))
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (5 / 32) false))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 149) false))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRL : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRL : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (1055 / 2048), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (1055 / 2048), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRRL : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (149 / 256), (1193 / 2048), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (149 / 256), (1193 / 2048), (133 / 512), (267 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true))))
            (Tree.split
              (Tree.witness (-39 / 64) true)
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
            (Tree.witness (-39 / 64) true)
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (1193 / 2048), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (1193 / 2048), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by
  have hl : left (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 3 = (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (149 / 256), (1193 / 2048), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 3 = (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (1193 / 2048), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by
  have hl : left (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 2 = (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (1055 / 2048), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 2 = (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (1055 / 2048), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by
  have hl : left (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-783 / 2048), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 1 = (⟨(-365 / 2048), (-91 / 512), (-783 / 2048), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (267 / 1024), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-192 / 149) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))))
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
              (Tree.witness (5 / 32) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (5 / 32) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRLTree : Tree :=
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
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-192 / 149) false)))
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (-39 / 64) true)))))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-39 / 64) true))
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (5 / 32) false))
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (5 / 32) false))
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
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-1638027 / 6250000) true)))))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRLRTree : Tree :=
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
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-192 / 149) false))
                        (Tree.witness (192 / 41) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-39 / 64) true)))
            (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (527 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (527 / 1024), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRLTree : Tree :=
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
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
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
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-192 / 149) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
          (Tree.witness (-1638027 / 6250000) true))))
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
                (Tree.witness (5 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (5 / 32) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (5 / 32) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLLL

end CFM.Six.PhaseCover
