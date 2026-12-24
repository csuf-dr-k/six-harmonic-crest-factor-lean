module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2LRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 59) false)
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.witness (32 / 21) false)))
          (Tree.witness (-192 / 115) false))
        (Tree.witness (24 / 17) false))
      (Tree.split
        (Tree.witness (-32 / 19) false)
        (Tree.witness (-64 / 11) true)))
    (Tree.split
      (Tree.witness (192 / 131) false)
      (Tree.split
        (Tree.witness (-16 / 9) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 35) true)
            (Tree.witness (192 / 143) false))
          (Tree.witness (-96 / 49) false)))))

private theorem cover2LRRLLLL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover2LRRLLLLTree (by decide +kernel)

private def cover2LRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.split
              (Tree.witness (-89 / 96) true)
              (Tree.witness (192 / 133) false)))
          (Tree.witness (-43 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.witness (192 / 133) false))
            (Tree.split
              (Tree.witness (-91 / 96) true)
              (Tree.witness (4 / 3) false)))
          (Tree.witness (-173 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (-161 / 192) true)))
            (Tree.witness (-7 / 8) true))
          (Tree.witness (-59 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 45) false)
                  (Tree.split
                    (Tree.witness (192 / 143) false)
                    (Tree.split
                      (Tree.witness (33 / 64) false)
                      (Tree.witness (-11 / 12) true))))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-173 / 192) true)
                        (Tree.witness (64 / 45) false))
                      (Tree.witness (-7 / 8) true))
                    (Tree.witness (-11 / 12) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25 / 48) false)
                      (Tree.split
                        (Tree.witness (-89 / 96) true)
                        (Tree.split
                          (Tree.witness (32 / 23) false)
                          (Tree.witness (-57 / 64) true))))
                    (Tree.witness (-29 / 32) true)))))
            (Tree.split
              (Tree.witness (-23 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 8) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-15 / 16) true)
                        (Tree.witness (192 / 137) false))
                      (Tree.witness (-89 / 96) true))
                    (Tree.witness (-23 / 24) true)))
                (Tree.witness (-175 / 192) true))))
          (Tree.witness (-181 / 192) true))))
    (Tree.split
      (Tree.witness (24 / 17) false)
      (Tree.split
        (Tree.witness (48 / 35) false)
        (Tree.split
          (Tree.witness (192 / 145) false)
          (Tree.witness (4 / 3) false)))))

private theorem cover2LRRLLLRLL : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover2LRRLLLRLLTree (by decide +kernel)

private def cover2LRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 12) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 11) true)
        (Tree.split
          (Tree.witness (-96 / 17) true)
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.witness (-96 / 17) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 25) false)
            (Tree.witness (-192 / 35) true))
          (Tree.split
            (Tree.witness (64 / 51) false)
            (Tree.witness (-32 / 17) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 25) false)
                (Tree.split
                  (Tree.witness (16 / 13) false)
                  (Tree.split
                    (Tree.witness (192 / 155) false)
                    (Tree.witness (-181 / 192) true))))
              (Tree.witness (96 / 73) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 19) true)
                (Tree.witness (-32 / 17) false))
              (Tree.witness (185 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-191 / 192) true)
              (Tree.witness (96 / 73) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (192 / 161) false)))))))

private theorem cover2LRRLLLRLR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover2LRRLLLRLRTree (by decide +kernel)


private theorem cover2LRRLLLRL : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRRLLLRLL) (hr.symm ▸ cover2LRRLLLRLR)

private def cover2LRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31 / 32) true)
      (Tree.witness (24 / 17) false))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.witness (-192 / 95) false))
            (Tree.witness (24 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 137) false)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.witness (-192 / 101) false))
            (Tree.split
              (Tree.witness (96 / 67) false)
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (96 / 71) false))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))))))

private theorem cover2LRRLLLRR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover2LRRLLLRRTree (by decide +kernel)


private theorem cover2LRRLLLR : Exterior true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2LRRLLLRL) (hr.symm ▸ cover2LRRLLLRR)


private theorem cover2LRRLLL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2LRRLLLL) (hr.symm ▸ cover2LRRLLLR)

private def cover2LRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 29) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 121) false)
                  (Tree.witness (96 / 71) false))
                (Tree.witness (-16 / 9) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 39) false)
                  (Tree.witness (48 / 35) false))
                (Tree.witness (-64 / 37) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (-51 / 64) true))
                  (Tree.witness (32 / 23) false))
                (Tree.split
                  (Tree.witness (-64 / 39) false)
                  (Tree.witness (64 / 47) false)))
              (Tree.split
                (Tree.witness (32 / 23) false)
                (Tree.witness (-24 / 13) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.witness (-37 / 48) true))
            (Tree.witness (-51 / 64) true))))
      (Tree.witness (-96 / 53) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 107) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 11) false)
                (Tree.witness (-192 / 107) false))
              (Tree.witness (96 / 65) false))
            (Tree.witness (192 / 137) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 101) false)
              (Tree.split
                (Tree.witness (19 / 48) false)
                (Tree.witness (-192 / 103) false)))
            (Tree.witness (-192 / 91) false))))
      (Tree.witness (-192 / 103) false)))

private theorem cover2LRRLLRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover2LRRLLRLTree (by decide +kernel)

private def cover2LRRLLRRLLLTree : Tree :=
  (Tree.witness (-7 / 8) true)

private theorem cover2LRRLLRRLLL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover2LRRLLRRLLLTree (by decide +kernel)

private def cover2LRRLLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 23) false)
          (Tree.witness (-77 / 96) true))
        (Tree.witness (64 / 47) false))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 73) false)
          (Tree.witness (-167 / 192) true))
        (Tree.witness (192 / 145) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 64) true)
        (Tree.witness (48 / 35) false))
      (Tree.split
        (Tree.witness (-179 / 192) true)
        (Tree.witness (192 / 145) false))))

private theorem cover2LRRLLRRLLRLL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover2LRRLLRRLLRLLTree (by decide +kernel)

private def cover2LRRLLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.witness (23 / 48) false)
              (Tree.witness (192 / 145) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (95 / 192) false)
                (Tree.witness (48 / 35) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 71) false)
                  (Tree.witness (-163 / 192) true))
                (Tree.witness (96 / 71) false)))
            (Tree.witness (31 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.witness (-53 / 64) true)))
              (Tree.split
                (Tree.witness (-175 / 192) true)
                (Tree.split
                  (Tree.witness (96 / 71) false)
                  (Tree.witness (-167 / 192) true))))
            (Tree.witness (-83 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.split
                (Tree.witness (-29 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 145) false)
                    (Tree.witness (95 / 192) false))
                  (Tree.witness (-27 / 32) true))))
            (Tree.witness (-157 / 192) true))))
      (Tree.split
        (Tree.witness (64 / 47) false)
        (Tree.split
          (Tree.witness (192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 64) false)
                (Tree.witness (192 / 145) false))
              (Tree.witness (48 / 37) false))
            (Tree.split
              (Tree.witness (83 / 192) false)
              (Tree.split
                (Tree.witness (43 / 96) false)
                (Tree.witness (192 / 145) false)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 25) false)
            (Tree.witness (-169 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 145) false)
                  (Tree.witness (-11 / 12) true))
                (Tree.witness (192 / 143) false))
              (Tree.split
                (Tree.witness (-179 / 192) true)
                (Tree.witness (96 / 73) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-185 / 192) true)
                (Tree.witness (4 / 3) false))
              (Tree.witness (-15 / 16) true))))
        (Tree.split
          (Tree.witness (-83 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.split
                  (Tree.witness (192 / 149) false)
                  (Tree.witness (-173 / 192) true)))
              (Tree.witness (-173 / 192) true))
            (Tree.witness (-91 / 96) true))))
      (Tree.witness (64 / 51) false)))

private theorem cover2LRRLLRRLLRLRL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2LRRLLRRLLRLRLTree (by decide +kernel)

private def cover2LRRLLRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (91 / 192) false)
      (Tree.split
        (Tree.witness (48 / 35) false)
        (Tree.witness (83 / 192) false)))
    (Tree.split
      (Tree.witness (-23 / 24) true)
      (Tree.split
        (Tree.witness (192 / 143) false)
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 96) true)
                (Tree.witness (96 / 73) false))
              (Tree.split
                (Tree.witness (-47 / 48) true)
                (Tree.witness (48 / 37) false)))
            (Tree.split
              (Tree.witness (5 / 12) false)
              (Tree.witness (-61 / 64) true)))))))

private theorem cover2LRRLLRRLLRLRR : Exterior true false true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover2LRRLLRRLLRLRRTree (by decide +kernel)


private theorem cover2LRRLLRRLLRLR : Exterior true false true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover2LRRLLRRLLRLRL) (hr.symm ▸ cover2LRRLLRRLLRLRR)


private theorem cover2LRRLLRRLLRL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2LRRLLRRLLRLL) (hr.symm ▸ cover2LRRLLRRLLRLR)

private def cover2LRRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-51 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.witness (-73 / 96) true))
        (Tree.split
          (Tree.witness (-15 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 48) true)
                  (Tree.split
                    (Tree.witness (-57 / 64) true)
                    (Tree.witness (192 / 155) false)))
                (Tree.witness (-163 / 192) true)))
            (Tree.witness (-167 / 192) true))))
      (Tree.witness (-5 / 6) true)))

private theorem cover2LRRLLRRLLRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover2LRRLLRRLLRRTree (by decide +kernel)


private theorem cover2LRRLLRRLLR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2LRRLLRRLLRL) (hr.symm ▸ cover2LRRLLRRLLRR)


private theorem cover2LRRLLRRLL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRRLLRRLLL) (hr.symm ▸ cover2LRRLLRRLLR)

private def cover2LRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-187 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 7) false)
              (Tree.witness (192 / 155) false))
            (Tree.witness (-32 / 17) false))
          (Tree.witness (-192 / 103) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 53) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-187 / 192) true)
                        (Tree.witness (32 / 25) false))
                      (Tree.witness (-24 / 13) false))
                    (Tree.witness (-63 / 64) true)))
                (Tree.witness (-23 / 24) true))
              (Tree.witness (64 / 55) false))
            (Tree.split
              (Tree.witness (-63 / 64) true)
              (Tree.split
                (Tree.witness (1) false)
                (Tree.split
                  (Tree.witness (-48 / 25) false)
                  (Tree.split
                    (Tree.witness (187 / 192) false)
                    (Tree.witness (-192 / 101) false))))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (64 / 51) false)
                (Tree.witness (-15 / 16) true)))
            (Tree.witness (-187 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-187 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 13) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 64) true)
                      (Tree.witness (-192 / 103) false))
                    (Tree.witness (-179 / 192) true)))
                (Tree.witness (-59 / 64) true)))
            (Tree.witness (-192 / 103) false))
          (Tree.witness (-185 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-181 / 192) true)
                        (Tree.witness (96 / 77) false))
                      (Tree.witness (-2) false))
                    (Tree.witness (-181 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-181 / 192) true)
                        (Tree.witness (192 / 157) false))
                      (Tree.split
                        (Tree.witness (-95 / 96) true)
                        (Tree.witness (6 / 5) false)))
                    (Tree.witness (-15 / 16) true)))
                (Tree.witness (-15 / 16) true)))
            (Tree.witness (-2) false))
          (Tree.witness (-1) true)))))

private theorem cover2LRRLLRRLR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover2LRRLLRRLRTree (by decide +kernel)


private theorem cover2LRRLLRRL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRRLLRRLL) (hr.symm ▸ cover2LRRLLRRLR)

private def cover2LRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 17) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (48 / 35) false)))
            (Tree.witness (64 / 45) false))
          (Tree.split
            (Tree.split
              (Tree.witness (85 / 192) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (32 / 25) false)))
            (Tree.split
              (Tree.witness (41 / 96) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (192 / 139) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 48) true)
            (Tree.split
              (Tree.witness (13 / 32) false)
              (Tree.witness (-1) true)))
          (Tree.witness (11 / 24) false))))
    (Tree.witness (-15 / 16) true))

private theorem cover2LRRLLRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover2LRRLLRRRTree (by decide +kernel)


private theorem cover2LRRLLRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2LRRLLRRL) (hr.symm ▸ cover2LRRLLRRR)


private theorem cover2LRRLLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2LRRLLRL) (hr.symm ▸ cover2LRRLLRR)


private theorem cover2LRRLL : Exterior true false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2LRRLLL) (hr.symm ▸ cover2LRRLLR)

private def cover2LRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 149) false)
          (Tree.split
            (Tree.witness (192 / 163) false)
            (Tree.witness (-67 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 9) true)
            (Tree.split
              (Tree.witness (-192 / 29) true)
              (Tree.witness (192 / 155) false)))
          (Tree.witness (96 / 85) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (4 / 3) false)
          (Tree.split
            (Tree.witness (64 / 53) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.witness (-96 / 5) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 145) false)
                    (Tree.witness (-67 / 96) true))
                  (Tree.witness (-24) true)))
              (Tree.witness (16 / 13) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 7) true)
            (Tree.split
              (Tree.witness (-192 / 23) true)
              (Tree.witness (64 / 51) false)))
          (Tree.witness (48 / 43) false))))
    (Tree.split
      (Tree.witness (32 / 27) false)
      (Tree.witness (32 / 27) false)))

private theorem cover2LRRLRL : Exterior true false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover2LRRLRLTree (by decide +kernel)

private def cover2LRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (192 / 151) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 47) false)
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (64 / 51) false)
              (Tree.split
                (Tree.witness (24 / 19) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (16 / 13) false))
      (Tree.witness (-145 / 192) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover2LRRLRRLLL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover2LRRLRRLLLTree (by decide +kernel)

private def cover2LRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 5) true)
              (Tree.witness (32 / 27) false))
            (Tree.witness (-48 / 7) true))
          (Tree.witness (-96 / 11) true))
        (Tree.split
          (Tree.witness (192 / 161) false)
          (Tree.split
            (Tree.witness (192 / 155) false)
            (Tree.witness (-64 / 7) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 5) true)
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.witness (-64 / 35) false)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-24 / 13) false)
              (Tree.split
                (Tree.witness (-96 / 11) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 35) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 7) true)
                  (Tree.witness (-151 / 192) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-64 / 33) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 157) false)
                (Tree.witness (-53 / 64) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-96 / 49) false)
              (Tree.split
                (Tree.witness (191 / 192) false)
                (Tree.witness (-137 / 192) true))))
          (Tree.split
            (Tree.witness (-25 / 32) true)
            (Tree.witness (-96 / 47) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 175) false)
          (Tree.split
            (Tree.witness (-21 / 32) true)
            (Tree.witness (-192 / 19) true)))
        (Tree.witness (96 / 85) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-3 / 4) true))))

private theorem cover2LRRLRRLLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover2LRRLRRLLRTree (by decide +kernel)


private theorem cover2LRRLRRLL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2LRRLRRLLL) (hr.symm ▸ cover2LRRLRRLLR)

private def cover2LRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (73 / 192) false)
              (Tree.split
                (Tree.witness (24 / 19) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.split
                (Tree.witness (-96 / 7) true)
                (Tree.split
                  (Tree.witness (21 / 64) false)
                  (Tree.witness (24 / 19) false)))))
          (Tree.split
            (Tree.witness (11 / 32) false)
            (Tree.witness (64 / 51) false)))
        (Tree.witness (192 / 149) false))
      (Tree.split
        (Tree.witness (71 / 192) false)
        (Tree.split
          (Tree.witness (-25 / 32) true)
          (Tree.witness (67 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 24) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (5 / 16) false)
              (Tree.witness (-71 / 96) true))))
        (Tree.split
          (Tree.witness (-149 / 192) true)
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.witness (64 / 51) false)
              (Tree.witness (-51 / 64) true)))))
      (Tree.witness (-73 / 96) true)))

private theorem cover2LRRLRRLRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover2LRRLRRLRLTree (by decide +kernel)

private def cover2LRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 19) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 95) false)
            (Tree.witness (-96 / 7) true))
          (Tree.witness (-32 / 15) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 77) false)
          (Tree.witness (-64 / 31) false))
        (Tree.witness (64 / 53) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 103) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 17) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 16) true)
                    (Tree.witness (-64 / 33) false))
                  (Tree.witness (-32 / 15) false)))
              (Tree.split
                (Tree.witness (31 / 96) false)
                (Tree.witness (-167 / 192) true))))
          (Tree.witness (-64 / 33) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 25) false)
            (Tree.witness (21 / 64) false))
          (Tree.witness (-2) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 33) false)
            (Tree.split
              (Tree.witness (6 / 5) false)
              (Tree.witness (-173 / 192) true)))
          (Tree.witness (-2) false))
        (Tree.witness (-96 / 43) false))))

private theorem cover2LRRLRRLRRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover2LRRLRRLRRLTree (by decide +kernel)

private def cover2LRRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 13) true)
            (Tree.witness (-137 / 192) true))
          (Tree.witness (-32 / 3) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 3) true)
            (Tree.witness (-48) true))
          (Tree.witness (-64 / 5) true)))
      (Tree.witness (64 / 57) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.split
                (Tree.witness (-192 / 17) true)
                (Tree.witness (-192 / 91) false)))
            (Tree.split
              (Tree.witness (-192 / 13) true)
              (Tree.witness (-51 / 64) true))))
        (Tree.split
          (Tree.witness (55 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.split
                (Tree.witness (9 / 32) false)
                (Tree.witness (-192 / 89) false)))
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.split
                (Tree.witness (23 / 96) false)
                (Tree.witness (-151 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.split
            (Tree.witness (-16 / 7) false)
            (Tree.witness (-53 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 55) false)
              (Tree.witness (-57 / 64) true))
            (Tree.witness (-83 / 96) true))
          (Tree.split
            (Tree.witness (-64 / 29) false)
            (Tree.split
              (Tree.witness (1) false)
              (Tree.witness (-169 / 192) true)))))))

private theorem cover2LRRLRRLRRR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover2LRRLRRLRRRTree (by decide +kernel)


private theorem cover2LRRLRRLRR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2LRRLRRLRRL) (hr.symm ▸ cover2LRRLRRLRRR)


private theorem cover2LRRLRRLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2LRRLRRLRL) (hr.symm ▸ cover2LRRLRRLRR)


private theorem cover2LRRLRRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2LRRLRRLL) (hr.symm ▸ cover2LRRLRRLR)

private def cover2LRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 79) false)
        (Tree.split
          (Tree.witness (-25 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 77) false)
                  (Tree.witness (-53 / 64) true))
                (Tree.witness (-151 / 192) true)))
            (Tree.witness (-25 / 32) true))))
      (Tree.split
        (Tree.witness (192 / 173) false)
        (Tree.witness (-77 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 41) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 155) false)
                  (Tree.witness (-83 / 96) true))
                (Tree.witness (-73 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 83) false)
                  (Tree.split
                    (Tree.witness (-64 / 31) false)
                    (Tree.split
                      (Tree.witness (96 / 85) false)
                      (Tree.witness (-2) false))))
                (Tree.witness (187 / 192) false)))
            (Tree.split
              (Tree.witness (-163 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 33) false)
                (Tree.witness (64 / 59) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 53) false)
                  (Tree.split
                    (Tree.witness (-41 / 48) true)
                    (Tree.split
                      (Tree.witness (48 / 41) false)
                      (Tree.witness (-43 / 48) true))))
                (Tree.witness (1) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (63 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (95 / 96) false)
                      (Tree.witness (-192 / 91) false))
                    (Tree.split
                      (Tree.witness (47 / 48) false)
                      (Tree.split
                        (Tree.witness (-181 / 192) true)
                        (Tree.witness (-48 / 23) false)))))
                (Tree.witness (15 / 16) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.witness (-27 / 32) true))
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.witness (32 / 29) false))))))
      (Tree.witness (64 / 59) false)))

private theorem cover2LRRLRRRL : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover2LRRLRRRLTree (by decide +kernel)

private def cover2LRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (16 / 13) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.witness (-79 / 96) true))
            (Tree.witness (17 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 48) false)
              (Tree.split
                (Tree.witness (37 / 96) false)
                (Tree.witness (-79 / 96) true)))
            (Tree.witness (67 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (192 / 163) false))
            (Tree.split
              (Tree.witness (-1 / 192) true)
              (Tree.witness (6 / 5) false)))
          (Tree.witness (-1 / 192) true))
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.split
            (Tree.witness (-79 / 96) true)
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.witness (-77 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 41) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.witness (-48 / 23) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 96) true)
                (Tree.witness (-167 / 192) true))
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.witness (-16 / 7) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (64 / 55) false))
              (Tree.witness (-50000000 / 18699419) false)))))
      (Tree.split
        (Tree.witness (95 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 48) true)
              (Tree.witness (64 / 59) false))
            (Tree.split
              (Tree.witness (-169 / 192) true)
              (Tree.witness (64 / 59) false)))
          (Tree.witness (192 / 181) false)))))

private theorem cover2LRRLRRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover2LRRLRRRRTree (by decide +kernel)


private theorem cover2LRRLRRR : Exterior true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2LRRLRRRL) (hr.symm ▸ cover2LRRLRRRR)


private theorem cover2LRRLRR : Exterior true false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2LRRLRRL) (hr.symm ▸ cover2LRRLRRR)


private theorem cover2LRRLR : Exterior true false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2LRRLRL) (hr.symm ▸ cover2LRRLRR)


private theorem cover2LRRL : Exterior true false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover2LRRLL) (hr.symm ▸ cover2LRRLR)

public theorem cover2LRRL_checked : Exterior true false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := cover2LRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLLTree : Tree :=
  (Tree.witness (5 / 32) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRLLTree : Tree :=
  (Tree.split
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
                  (Tree.witness (25000000 / 5300587) true))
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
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
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-39 / 64) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true))))
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-60607241 / 100000000) true))))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-39 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-39 / 64) true)))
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
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))))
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
                (Tree.witness (15679283 / 100000000) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRRTree : Tree :=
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
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (5 / 32) false)))
              (Tree.witness (192 / 41) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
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
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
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
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLR_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRRLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (29 / 192) false)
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
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRR_checked : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLRLRLRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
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
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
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
          (Tree.witness (-59 / 96) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-59 / 96) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-13 / 48) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLRTree : Tree :=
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
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-53 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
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
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (192 / 41) true)))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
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
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-13 / 48) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-59 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-59 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true))
        (Tree.witness (-59 / 96) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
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
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (32 / 7) true)))
    (Tree.witness (-119 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-119 / 192) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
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
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-13 / 48) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-53 / 192) true))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.witness (-53 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-9 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true)))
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
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-53 / 192) true)))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))))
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
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLRLTree : Tree :=
  (Tree.split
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
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-9 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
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
                  (Tree.witness (-13 / 48) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-13 / 48) true)))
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
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-59 / 96) true)))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-13 / 48) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-59 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.witness (-59 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLRTree : Tree :=
  (Tree.witness (-53 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLL_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLL
private def cover7LRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-27 / 32) true)))
          (Tree.witness (48 / 11) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 161) false)
              (Tree.witness (-19 / 96) true))
            (Tree.witness (32 / 27) false))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 57) false)
              (Tree.witness (-19 / 96) true))
            (Tree.witness (61 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 192) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-91 / 96) true)))
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.split
                (Tree.witness (11 / 12) false)
                (Tree.split
                  (Tree.witness (47 / 48) false)
                  (Tree.witness (-15 / 16) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 16) true)
                  (Tree.witness (-11 / 12) true))
                (Tree.witness (-31 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (191 / 192) false)
                (Tree.witness (-57 / 64) true))
              (Tree.witness (64 / 61) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.witness (64 / 51) false))
          (Tree.witness (192 / 47) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 64) true)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 41) false)
                  (Tree.witness (-47 / 48) true))
                (Tree.witness (48 / 13) true))))
          (Tree.split
            (Tree.witness (-187 / 192) true)
            (Tree.witness (48 / 13) true))))))

private theorem cover7LRRLRRRL : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover7LRRLRRRLTree (by decide +kernel)

private def cover7LRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 169) false)
        (Tree.split
          (Tree.witness (-155 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-53 / 64) true)
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-155 / 192) true))))
      (Tree.witness (96 / 23) true))
    (Tree.split
      (Tree.witness (192 / 175) false)
      (Tree.split
        (Tree.witness (63 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 43) false)
            (Tree.split
              (Tree.witness (96 / 85) false)
              (Tree.witness (187 / 192) false)))
          (Tree.witness (192 / 175) false)))))

private theorem cover7LRRLRRRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover7LRRLRRRRTree (by decide +kernel)


private theorem cover7LRRLRRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7LRRLRRRL) (hr.symm ▸ cover7LRRLRRRR)

public theorem cover7LRRLRRR_checked : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover7LRRLRRR

end CFM.Six.PhaseCover
