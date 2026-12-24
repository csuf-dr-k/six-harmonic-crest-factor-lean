module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LRLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 17) false)
          (Tree.split
            (Tree.witness (-149 / 192) true)
            (Tree.witness (-16 / 11) false)))
        (Tree.witness (-149 / 192) true))
      (Tree.witness (-149 / 192) true))
    (Tree.witness (-77 / 96) true))

private theorem cover3LRLLRRLLLL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover3LRLLRRLLLLTree (by decide +kernel)

private def cover3LRLLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 23) false)
              (Tree.witness (16 / 11) false))
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.witness (-192 / 133) false))))
          (Tree.witness (64 / 43) false))
        (Tree.split
          (Tree.witness (-32 / 21) false)
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.split
              (Tree.witness (-32 / 21) false)
              (Tree.witness (192 / 137) false)))))
      (Tree.witness (-96 / 65) false))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 71) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 145) false)
                (Tree.witness (-155 / 192) true))
              (Tree.witness (64 / 17) true)))
          (Tree.witness (192 / 137) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-73 / 96) true)
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.split
              (Tree.split
                (Tree.witness (4) true)
                (Tree.witness (-19 / 24) true))
              (Tree.witness (192 / 49) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 131) false)
              (Tree.witness (-13 / 16) true))
            (Tree.witness (-161 / 192) true))
          (Tree.split
            (Tree.witness (96 / 71) false)
            (Tree.split
              (Tree.witness (-96 / 61) false)
              (Tree.split
                (Tree.witness (48 / 13) true)
                (Tree.witness (-27 / 32) true))))))))

private theorem cover3LRLLRRLLLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover3LRLLRRLLLRLTree (by decide +kernel)

private def cover3LRLLRRLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-139 / 192) true)
            (Tree.witness (-192 / 131) false))
          (Tree.witness (-37 / 48) true))
        (Tree.witness (-25 / 32) true))
      (Tree.witness (-51 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 45) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 131) false)
              (Tree.witness (96 / 65) false))
            (Tree.witness (-192 / 127) false)))
        (Tree.witness (96 / 25) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.witness (192 / 53) true))
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.split
                (Tree.witness (32 / 9) true)
                (Tree.witness (-49 / 64) true))))
          (Tree.witness (-73 / 96) true))
        (Tree.witness (-37 / 48) true))))

private theorem cover3LRLLRRLLLRRLLL : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 cover3LRLLRRLLLRRLLLTree (by decide +kernel)

private def cover3LRLLRRLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 43) false)
        (Tree.witness (-155 / 192) true))
      (Tree.witness (-157 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 21) false)
              (Tree.witness (16 / 11) false))
            (Tree.witness (-192 / 121) false))
          (Tree.witness (-3 / 2) false))
        (Tree.split
          (Tree.witness (192 / 143) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.witness (192 / 53) true))
            (Tree.witness (-8 / 5) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 67) false)
                    (Tree.witness (-192 / 125) false))
                  (Tree.witness (32 / 9) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-37 / 48) true)
                      (Tree.split
                        (Tree.witness (-155 / 192) true)
                        (Tree.witness (192 / 137) false)))
                    (Tree.witness (-51 / 64) true))
                  (Tree.witness (-13 / 16) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 21) false)
                  (Tree.witness (-79 / 96) true))
                (Tree.witness (-53 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 139) false)
                      (Tree.witness (-96 / 61) false))
                    (Tree.witness (-192 / 125) false))
                  (Tree.split
                    (Tree.witness (32 / 23) false)
                    (Tree.witness (-96 / 61) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-155 / 192) true)
                        (Tree.split
                          (Tree.witness (192 / 137) false)
                          (Tree.witness (-155 / 192) true)))
                      (Tree.split
                        (Tree.witness (-155 / 192) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-8 / 5) false)
                            (Tree.witness (48 / 35) false))
                          (Tree.witness (-155 / 192) true))))
                    (Tree.witness (-19 / 24) true))
                  (Tree.witness (-79 / 96) true)))))
          (Tree.split
            (Tree.witness (-145 / 192) true)
            (Tree.witness (-192 / 121) false)))
        (Tree.witness (-51 / 64) true))))

private theorem cover3LRLLRRLLLRRLLR : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 cover3LRLLRRLLLRRLLRTree (by decide +kernel)


private theorem cover3LRLLRRLLLRRLL : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3LRLLRRLLLRRLLL) (hr.symm ▸ cover3LRLLRRLLLRRLLR)

private def cover3LRLLRRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-51 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 133) false)
          (Tree.witness (-149 / 192) true))
        (Tree.witness (-19 / 24) true)))
    (Tree.split
      (Tree.witness (-157 / 192) true)
      (Tree.split
        (Tree.witness (-192 / 127) false)
        (Tree.witness (-13 / 16) true))))

private theorem cover3LRLLRRLLLRRLR : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 cover3LRLLRRLLLRRLRTree (by decide +kernel)


private theorem cover3LRLLRRLLLRRL : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRLLRRLLLRRLL) (hr.symm ▸ cover3LRLLRRLLLRRLR)

private def cover3LRLLRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 17) true)
      (Tree.split
        (Tree.witness (-161 / 192) true)
        (Tree.witness (24 / 7) true)))
    (Tree.witness (-155 / 192) true))

private theorem cover3LRLLRRLLLRRR : Exterior true false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 cover3LRLLRRLLLRRRTree (by decide +kernel)


private theorem cover3LRLLRRLLLRR : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3LRLLRRLLLRRL) (hr.symm ▸ cover3LRLLRRLLLRRR)


private theorem cover3LRLLRRLLLR : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3LRLLRRLLLRL) (hr.symm ▸ cover3LRLLRRLLLRR)


private theorem cover3LRLLRRLLL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LRLLRRLLLL) (hr.symm ▸ cover3LRLLRRLLLR)

private def cover3LRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (89 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 11) false)
                (Tree.witness (179 / 192) false))
              (Tree.split
                (Tree.witness (-96 / 65) false)
                (Tree.split
                  (Tree.witness (192 / 169) false)
                  (Tree.witness (-13 / 16) true)))))
          (Tree.split
            (Tree.witness (155 / 192) false)
            (Tree.split
              (Tree.witness (167 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 48) false)
                  (Tree.witness (15 / 16) false))
                (Tree.witness (27 / 32) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 24) true)
            (Tree.witness (-192 / 133) false))
          (Tree.split
            (Tree.witness (149 / 192) false)
            (Tree.split
              (Tree.witness (79 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (43 / 48) false)
                  (Tree.witness (55 / 64) false))
                (Tree.witness (51 / 64) false))))))
      (Tree.witness (173 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-157 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-79 / 96) true)
                    (Tree.split
                      (Tree.witness (-79 / 96) true)
                      (Tree.split
                        (Tree.witness (-3 / 2) false)
                        (Tree.witness (-5 / 6) true))))
                  (Tree.witness (-53 / 64) true))
                (Tree.witness (-55 / 64) true))
              (Tree.witness (-83 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (27 / 32) false)
              (Tree.witness (-77 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (89 / 96) false))
              (Tree.witness (1 / 16) false))))
        (Tree.split
          (Tree.witness (-161 / 192) true)
          (Tree.split
            (Tree.witness (-77 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-79 / 96) true)
                    (Tree.witness (1 / 16) false))
                  (Tree.witness (-192 / 125) false))
                (Tree.witness (-161 / 192) true))
              (Tree.witness (-41 / 48) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 48) true)
          (Tree.witness (89 / 96) false))
        (Tree.witness (-163 / 192) true))))

private theorem cover3LRLLRRLLRL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover3LRLLRRLLRLTree (by decide +kernel)

private def cover3LRLLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 127) false)
              (Tree.witness (96 / 79) false))
            (Tree.split
              (Tree.witness (-32 / 21) false)
              (Tree.split
                (Tree.witness (64 / 55) false)
                (Tree.witness (-192 / 125) false))))
          (Tree.split
            (Tree.witness (24 / 19) false)
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.witness (192 / 157) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 181) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 89) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (187 / 192) false)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-192 / 125) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (23 / 24) false)))
          (Tree.split
            (Tree.witness (16 / 15) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-32 / 19) false))
              (Tree.witness (1) false)))))
      (Tree.split
        (Tree.witness (-192 / 125) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 31) false)
              (Tree.witness (83 / 96) false))
            (Tree.split
              (Tree.witness (-64 / 41) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 125) false)
                  (Tree.witness (5 / 6) false))
                (Tree.witness (-48 / 31) false))))
          (Tree.witness (-32 / 19) false))))
    (Tree.split
      (Tree.witness (64 / 57) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (63 / 64) false)
            (Tree.witness (-41 / 48) true))
          (Tree.split
            (Tree.witness (16 / 13) false)
            (Tree.split
              (Tree.witness (-8 / 5) false)
              (Tree.witness (48 / 41) false))))
        (Tree.witness (179 / 192) false))))

private theorem cover3LRLLRRLLRRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover3LRLLRRLLRRLTree (by decide +kernel)

private def cover3LRLLRRLLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 61) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-163 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.witness (-41 / 48) true)))
          (Tree.split
            (Tree.witness (-157 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 121) false)
                (Tree.witness (192 / 161) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-41 / 48) true)
                    (Tree.split
                      (Tree.witness (-83 / 96) true)
                      (Tree.split
                        (Tree.witness (-8 / 5) false)
                        (Tree.witness (-167 / 192) true))))
                  (Tree.witness (-55 / 64) true))
                (Tree.witness (-169 / 192) true)))))
        (Tree.witness (-96 / 61) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 64) true)
          (Tree.witness (13 / 192) false))
        (Tree.witness (-27 / 32) true))
      (Tree.witness (-169 / 192) true)))

private theorem cover3LRLLRRLLRRRLLLL : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 cover3LRLLRRLLRRRLLLLTree (by decide +kernel)

private def cover3LRLLRRLLRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 59) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.witness (-8 / 5) false)
              (Tree.witness (-163 / 192) true)))
          (Tree.witness (64 / 47) false))
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 59) false)
                  (Tree.split
                    (Tree.witness (-48 / 29) false)
                    (Tree.witness (16 / 13) false)))
                (Tree.witness (-8 / 5) false))
              (Tree.witness (192 / 163) false)))
          (Tree.witness (96 / 77) false)))
      (Tree.witness (-96 / 59) false)))

private theorem cover3LRLLRRLLRRRLLLRL : Exterior true false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 1 cover3LRLLRRLLRRRLLLRLTree (by decide +kernel)

private def cover3LRLLRRLLRRRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 121) false)
        (Tree.witness (-53 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-8 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.witness (4 / 3) false)
              (Tree.split
                (Tree.witness (-192 / 119) false)
                (Tree.witness (4 / 3) false)))
            (Tree.witness (-192 / 121) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 121) false)
                  (Tree.witness (-161 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-8 / 5) false)
                    (Tree.split
                      (Tree.witness (192 / 143) false)
                      (Tree.witness (-192 / 121) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-79 / 96) true)
                          (Tree.witness (-11 / 32) true))
                        (Tree.witness (-11 / 32) true))
                      (Tree.witness (-13 / 16) true))
                    (Tree.witness (-161 / 192) true))))
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (5 / 96) false))))
            (Tree.witness (-8 / 5) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.split
                (Tree.witness (-55 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 37) false)
                      (Tree.witness (-161 / 192) true))
                    (Tree.witness (-55 / 64) true))
                  (Tree.witness (-83 / 96) true))))
            (Tree.witness (-163 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 119) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 119) false)
              (Tree.witness (3 / 64) false))
            (Tree.witness (-8 / 5) false)))
        (Tree.witness (3 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 39) false)
                (Tree.split
                  (Tree.witness (-96 / 59) false)
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (48 / 37) false))))
              (Tree.witness (-21 / 64) true))
            (Tree.witness (-96 / 59) false)))
        (Tree.split
          (Tree.witness (5 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (-41 / 48) true))
                  (Tree.witness (-55 / 64) true)))
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.witness (7 / 192) false)))))))

private theorem cover3LRLLRRLLRRRLLLRRLL : Exterior true false false (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 3 cover3LRLLRRLLRRRLLLRRLLTree (by decide +kernel)

private def cover3LRLLRRLLRRRLLLRRLRTree : Tree :=
  (Tree.witness (-96 / 59) false)

private theorem cover3LRLLRRLLRRRLLLRRLR : Exterior true false false (⟨(-1 / 8), (0), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 3 cover3LRLLRRLLRRRLLLRRLRTree (by decide +kernel)


private theorem cover3LRLLRRLLRRRLLLRRL : Exterior true false false (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-7 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (0), (1 / 8), (-7 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRLLRRLLRRRLLLRRLL) (hr.symm ▸ cover3LRLLRRLLRRRLLLRRLR)

private def cover3LRLLRRLLRRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 145) false)
              (Tree.witness (-5 / 6) true))
            (Tree.witness (-55 / 64) true))
          (Tree.witness (-167 / 192) true)))
      (Tree.split
        (Tree.witness (-41 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 73) false)
                    (Tree.witness (-7 / 8) true))
                  (Tree.witness (192 / 145) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 155) false)
                    (Tree.witness (-83 / 96) true))
                  (Tree.witness (96 / 77) false)))
              (Tree.witness (-32 / 19) false))
            (Tree.split
              (Tree.witness (96 / 77) false)
              (Tree.witness (-169 / 192) true)))
          (Tree.witness (-7 / 8) true))))
    (Tree.split
      (Tree.witness (-41 / 48) true)
      (Tree.split
        (Tree.witness (-85 / 96) true)
        (Tree.split
          (Tree.witness (-192 / 115) false)
          (Tree.witness (-43 / 48) true)))))

private theorem cover3LRLLRRLLRRRLLLRRR : Exterior true false false (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 2 cover3LRLLRRLLRRRLLLRRRTree (by decide +kernel)


private theorem cover3LRLLRRLLRRRLLLRR : Exterior true false false (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (0), (1 / 8), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover3LRLLRRLLRRRLLLRRL) (hr.symm ▸ cover3LRLLRRLLRRRLLLRRR)


private theorem cover3LRLLRRLLRRRLLLR : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover3LRLLRRLLRRRLLLRL) (hr.symm ▸ cover3LRLLRRLLRRRLLLRR)


private theorem cover3LRLLRRLLRRRLLL : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover3LRLLRRLLRRRLLLL) (hr.symm ▸ cover3LRLLRRLLRRRLLLR)

private def cover3LRLLRRLLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (1 / 24) false)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-96 / 61) false)
          (Tree.witness (7 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 24) false)
              (Tree.witness (1 / 16) false))
            (Tree.split
              (Tree.witness (12 / 11) false)
              (Tree.split
                (Tree.witness (11 / 192) false)
                (Tree.witness (96 / 89) false))))
          (Tree.witness (3 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (181 / 192) false)
              (Tree.witness (-7 / 8) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 121) false)
                (Tree.witness (15 / 16) false))
              (Tree.split
                (Tree.witness (-192 / 119) false)
                (Tree.witness (-85 / 96) true))))
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.split
              (Tree.witness (175 / 192) false)
              (Tree.witness (7 / 192) false))))))
    (Tree.split
      (Tree.witness (7 / 192) false)
      (Tree.split
        (Tree.witness (3 / 64) false)
        (Tree.split
          (Tree.witness (-43 / 48) true)
          (Tree.witness (1 / 32) false)))))

private theorem cover3LRLLRRLLRRRLLRL : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (3 / 4)⟩ : Box) 0 cover3LRLLRRLLRRRLLRLTree (by decide +kernel)

private def cover3LRLLRRLLRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-192 / 119) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 57) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-64 / 39) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (192 / 175) false)))
          (Tree.split
            (Tree.witness (96 / 79) false)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (192 / 163) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 29) false)
            (Tree.split
              (Tree.witness (-96 / 59) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-83 / 96) true)
                  (Tree.witness (192 / 181) false))
                (Tree.witness (-167 / 192) true))))
          (Tree.witness (-192 / 113) false))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 47) false)
            (Tree.witness (5 / 96) false))
          (Tree.witness (-29 / 96) true)))))

private theorem cover3LRLLRRLLRRRLLRRL : Exterior true false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) 1 cover3LRLLRRLLRRRLLRRLTree (by decide +kernel)

private def cover3LRLLRRLLRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 24) false)
          (Tree.split
            (Tree.witness (-48 / 29) false)
            (Tree.witness (5 / 192) false)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 24) false)
              (Tree.split
                (Tree.witness (5 / 96) false)
                (Tree.witness (-43 / 48) true)))
            (Tree.witness (-43 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (3 / 64) false)
                    (Tree.witness (-61 / 192) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 155) false)
                      (Tree.witness (-29 / 32) true))
                    (Tree.witness (192 / 155) false))
                  (Tree.witness (-61 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-57 / 64) true)
                    (Tree.split
                      (Tree.witness (96 / 77) false)
                      (Tree.witness (-173 / 192) true)))
                  (Tree.witness (1 / 24) false))))
            (Tree.witness (1 / 24) false)))
        (Tree.witness (1 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.witness (-175 / 192) true))
            (Tree.witness (-11 / 12) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 19) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-57 / 64) true)
                  (Tree.split
                    (Tree.witness (-43 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-61 / 192) true)
                        (Tree.witness (-173 / 192) true))
                      (Tree.witness (-29 / 32) true))))
                (Tree.witness (-43 / 48) true)))
            (Tree.witness (-85 / 96) true)))
        (Tree.witness (5 / 192) false))))

private theorem cover3LRLLRRLLRRRLLRRR : Exterior true false false (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) 1 cover3LRLLRRLLRRRLLRRRTree (by decide +kernel)


private theorem cover3LRLLRRLLRRRLLRR : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 8), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover3LRLLRRLLRRRLLRRL) (hr.symm ▸ cover3LRLLRRLLRRRLLRRR)


private theorem cover3LRLLRRLLRRRLLR : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover3LRLLRRLLRRRLLRL) (hr.symm ▸ cover3LRLLRRLLRRRLLRR)


private theorem cover3LRLLRRLLRRRLL : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3LRLLRRLLRRRLLL) (hr.symm ▸ cover3LRLLRRLLRRRLLR)

private def cover3LRLLRRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 119) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 121) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 61) false)
              (Tree.split
                (Tree.witness (161 / 192) false)
                (Tree.split
                  (Tree.witness (169 / 192) false)
                  (Tree.split
                    (Tree.witness (3 / 64) false)
                    (Tree.witness (-7 / 8) true)))))
            (Tree.witness (-96 / 61) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-163 / 192) true)
              (Tree.witness (5 / 192) false))
            (Tree.witness (-96 / 61) false))
          (Tree.witness (-57 / 64) true)))
      (Tree.split
        (Tree.witness (-32 / 19) false)
        (Tree.split
          (Tree.witness (-32 / 19) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.split
                  (Tree.witness (-12 / 7) false)
                  (Tree.witness (1 / 48) false))))
            (Tree.witness (-48 / 29) false))))))

private theorem cover3LRLLRRLLRRRLR : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 3 cover3LRLLRRLLRRRLRTree (by decide +kernel)


private theorem cover3LRLLRRLLRRRL : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRLLRRLLRRRLL) (hr.symm ▸ cover3LRLLRRLLRRRLR)

private def cover3LRLLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-83 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 155) false)
              (Tree.split
                (Tree.witness (6 / 5) false)
                (Tree.witness (8 / 7) false)))
            (Tree.witness (64 / 53) false))
          (Tree.witness (-85 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (91 / 96) false)
          (Tree.witness (-175 / 192) true))
        (Tree.split
          (Tree.witness (1) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 64) true)
                  (Tree.split
                    (Tree.witness (96 / 85) false)
                    (Tree.witness (-181 / 192) true)))
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.split
                    (Tree.witness (1) false)
                    (Tree.witness (-89 / 96) true))))
              (Tree.split
                (Tree.witness (-59 / 64) true)
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 24) false)
                        (Tree.split
                          (Tree.witness (-89 / 96) true)
                          (Tree.witness (1 / 48) false)))
                      (Tree.witness (-179 / 192) true))
                    (Tree.witness (-91 / 96) true)))))
            (Tree.witness (-61 / 64) true)))))
    (Tree.split
      (Tree.witness (-83 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 32) true)
                (Tree.witness (13 / 16) false))
              (Tree.witness (-11 / 12) true))
            (Tree.witness (-89 / 96) true))
          (Tree.witness (-15 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-169 / 192) true)
                  (Tree.witness (-192 / 113) false))
                (Tree.witness (179 / 192) false))
              (Tree.witness (-192 / 115) false))
            (Tree.witness (179 / 192) false))
          (Tree.witness (-89 / 96) true)))))

private theorem cover3LRLLRRLLRRRR : Exterior true false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 cover3LRLLRRLLRRRRTree (by decide +kernel)


private theorem cover3LRLLRRLLRRR : Exterior true false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3LRLLRRLLRRRL) (hr.symm ▸ cover3LRLLRRLLRRRR)


private theorem cover3LRLLRRLLRR : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3LRLLRRLLRRL) (hr.symm ▸ cover3LRLLRRLLRRR)


private theorem cover3LRLLRRLLR : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LRLLRRLLRL) (hr.symm ▸ cover3LRLLRRLLRR)


private theorem cover3LRLLRRLL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LRLLRRLLL) (hr.symm ▸ cover3LRLLRRLLR)

private def cover3LRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-79 / 96) true)
      (Tree.split
        (Tree.witness (-32 / 21) false)
        (Tree.witness (-13 / 16) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.split
                (Tree.witness (3 / 4) false)
                (Tree.witness (-96 / 65) false)))
            (Tree.witness (-163 / 192) true))
          (Tree.witness (-161 / 192) true))
        (Tree.witness (-27 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 125) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 31) false)
              (Tree.split
                (Tree.witness (151 / 192) false)
                (Tree.witness (-48 / 29) false)))
            (Tree.witness (-59 / 64) true)))
        (Tree.split
          (Tree.witness (-192 / 121) false)
          (Tree.witness (-11 / 12) true)))))

private theorem cover3LRLLRRLR : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover3LRLLRRLRTree (by decide +kernel)


private theorem cover3LRLLRRL : Exterior true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRLLRRLL) (hr.symm ▸ cover3LRLLRRLR)

private def cover3LRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 16) true)
                (Tree.witness (192 / 43) true))
              (Tree.witness (-155 / 192) true))
            (Tree.witness (-5 / 6) true))
          (Tree.witness (41 / 48) false))
        (Tree.witness (-161 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (187 / 192) false)
                  (Tree.witness (-167 / 192) true))
                (Tree.witness (24 / 7) true))))
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.witness (163 / 192) false)
                (Tree.witness (64 / 17) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 17) true)
            (Tree.witness (-53 / 64) true))
          (Tree.witness (64 / 19) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (19 / 24) false)
        (Tree.split
          (Tree.witness (-161 / 192) true)
          (Tree.witness (51 / 64) false)))
      (Tree.split
        (Tree.witness (179 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-167 / 192) true)
              (Tree.witness (91 / 96) false))
            (Tree.witness (-11 / 12) true))
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 5) true)
              (Tree.witness (55 / 64) false))
            (Tree.witness (-89 / 96) true))))))

private theorem cover3LRLLRRRL : Exterior true false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover3LRLLRRRLTree (by decide +kernel)

private def cover3LRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-163 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 16) true)
                    (Tree.split
                      (Tree.witness (192 / 49) true)
                      (Tree.witness (-83 / 96) true)))
                  (Tree.witness (-55 / 64) true)))
              (Tree.witness (-41 / 48) true))
            (Tree.witness (-43 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-161 / 192) true)
                (Tree.witness (32 / 9) true))
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-161 / 192) true)
                    (Tree.witness (17 / 24) false))
                  (Tree.witness (-85 / 96) true))))
            (Tree.witness (-43 / 48) true)))
        (Tree.witness (-85 / 96) true)))
    (Tree.split
      (Tree.witness (-27 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-57 / 64) true)
              (Tree.witness (143 / 192) false))
            (Tree.witness (-61 / 64) true))
          (Tree.witness (143 / 192) false))
        (Tree.witness (-91 / 96) true))))

private theorem cover3LRLLRRRR : Exterior true false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover3LRLLRRRRTree (by decide +kernel)


private theorem cover3LRLLRRR : Exterior true false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRLLRRRL) (hr.symm ▸ cover3LRLLRRRR)


private theorem cover3LRLLRR : Exterior true false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LRLLRRL) (hr.symm ▸ cover3LRLLRRR)

public theorem cover3LRLLRR_checked : Exterior true false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := cover3LRLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLLTree : Tree :=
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
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-50000000 / 18699419) true)))))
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
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true))))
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
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-29 / 48) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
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
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-13 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true))))))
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
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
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
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRLTree : Tree :=
  (Tree.witness (-48 / 37) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (192 / 41) true)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))))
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
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.witness (-39 / 64) true))
        (Tree.split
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
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-13 / 48) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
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
              (Tree.witness (-55 / 192) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (-7 / 24) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLLTree : Tree :=
  (Tree.split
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
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-48 / 37) false)))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (192 / 41) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-53 / 192) true)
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
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (192 / 41) true)))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-53 / 192) true))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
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
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-55 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-13 / 48) true))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-9 / 32) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLRRTree : Tree :=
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
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRRTree : Tree :=
  (Tree.witness (-55 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-29 / 96) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-19 / 64) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-55 / 192) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-55 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-55 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-60607241 / 100000000) true))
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-9 / 32) true))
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
        (Tree.witness (-53 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (32 / 7) true)))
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (32 / 7) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-55 / 192) true))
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
          (Tree.witness (-9 / 32) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRRTree : Tree :=
  (Tree.witness (-9 / 32) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (37 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (37 / 64), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-29 / 96) true)))))
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-29 / 96) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-7 / 24) true)))))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRL

end CFM.Six.PhaseCover
