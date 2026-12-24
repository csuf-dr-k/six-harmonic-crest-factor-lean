module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 53) true)
            (Tree.witness (73 / 192) false))
          (Tree.split
            (Tree.witness (-96 / 25) true)
            (Tree.split
              (Tree.witness (37 / 96) false)
              (Tree.split
                (Tree.witness (-85 / 96) true)
                (Tree.witness (25 / 64) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 53) true)
            (Tree.split
              (Tree.witness (3 / 8) false)
              (Tree.witness (-7 / 8) true)))
          (Tree.split
            (Tree.witness (-96 / 25) true)
            (Tree.witness (-55 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.witness (-24 / 5) true))
            (Tree.witness (1 / 3) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 48) false)
              (Tree.split
                (Tree.witness (-192 / 49) true)
                (Tree.witness (31 / 96) false)))
            (Tree.witness (31 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 41) true)
                (Tree.witness (1 / 3) false))
              (Tree.witness (-96 / 19) true))
            (Tree.witness (23 / 64) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-4) true)
            (Tree.witness (-61 / 64) true))
          (Tree.split
            (Tree.witness (-192 / 47) true)
            (Tree.witness (-31 / 32) true))))
      (Tree.split
        (Tree.witness (-192 / 37) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 41) true)
            (Tree.split
              (Tree.witness (19 / 48) false)
              (Tree.witness (-192 / 37) true)))
          (Tree.witness (-192 / 37) true)))))

private theorem cover2RLRLLLLL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover2RLRLLLLLTree (by decide +kernel)

private def cover2RLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (23 / 64) false)
        (Tree.split
          (Tree.witness (1 / 3) false)
          (Tree.split
            (Tree.witness (-29 / 32) true)
            (Tree.witness (59 / 192) false))))
      (Tree.witness (19 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (77 / 192) false)
              (Tree.witness (-31 / 32) true))
            (Tree.split
              (Tree.witness (29 / 96) false)
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-175 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (61 / 192) false))
              (Tree.witness (-1) true))))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 96) false)
              (Tree.witness (-192 / 35) true))
            (Tree.witness (17 / 48) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 96) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (59 / 192) false)))
            (Tree.witness (21 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 48) false)
              (Tree.witness (-96 / 17) true))
            (Tree.split
              (Tree.witness (53 / 192) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (9 / 32) false))))))))

private theorem cover2RLRLLLLR : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover2RLRLLLLRTree (by decide +kernel)


private theorem cover2RLRLLLL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLRLLLLL) (hr.symm ▸ cover2RLRLLLLR)

private def cover2RLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.witness (-96 / 61) false))
            (Tree.witness (-79 / 96) true))
          (Tree.witness (-41 / 48) true))
        (Tree.witness (-163 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (37 / 96) false)
                    (Tree.witness (-145 / 192) true))
                  (Tree.witness (-3 / 4) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (-32 / 7) true)
                (Tree.split
                  (Tree.witness (-192 / 37) true)
                  (Tree.split
                    (Tree.witness (73 / 192) false)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (17 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 48) false)
                  (Tree.witness (-155 / 192) true))
                (Tree.witness (1 / 3) false))))
          (Tree.witness (-49 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.witness (-71 / 96) true)))
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.witness (35 / 96) false))))
          (Tree.witness (-155 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 115) false)
        (Tree.witness (-89 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 59) false)
                (Tree.split
                  (Tree.witness (-192 / 109) false)
                  (Tree.witness (-139 / 192) true)))
              (Tree.witness (-64 / 35) false))
            (Tree.witness (-192 / 107) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 96) true)
                (Tree.witness (-6) true))
              (Tree.witness (-16 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.witness (-96 / 17) true))
            (Tree.split
              (Tree.witness (-29 / 32) true)
              (Tree.witness (-64 / 33) false)))))))

private theorem cover2RLRLLLRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover2RLRLLLRLTree (by decide +kernel)

private def cover2RLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (77 / 192) false)
              (Tree.witness (-11 / 12) true))
            (Tree.split
              (Tree.witness (65 / 192) false)
              (Tree.witness (-175 / 192) true)))
          (Tree.witness (-181 / 192) true))
        (Tree.witness (-23 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.split
                (Tree.witness (-29 / 32) true)
                (Tree.witness (65 / 192) false)))
            (Tree.witness (23 / 64) false)))
        (Tree.split
          (Tree.witness (35 / 96) false)
          (Tree.witness (-149 / 192) true))))
    (Tree.split
      (Tree.witness (-187 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 53) false)
                (Tree.witness (61 / 192) false))
              (Tree.witness (-48 / 25) false))
            (Tree.split
              (Tree.witness (65 / 192) false)
              (Tree.witness (-192 / 95) false)))
          (Tree.witness (-96 / 49) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (17 / 48) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (-192 / 31) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (53 / 192) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 64) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true)))))
          (Tree.witness (-185 / 192) true)))))

private theorem cover2RLRLLLRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover2RLRLLLRRTree (by decide +kernel)


private theorem cover2RLRLLLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLRLLLRL) (hr.symm ▸ cover2RLRLLLRR)


private theorem cover2RLRLLL : Exterior true false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLRLLLL) (hr.symm ▸ cover2RLRLLLR)

private def cover2RLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 55) true)
            (Tree.witness (-57 / 64) true))
          (Tree.witness (-5 / 6) true))
        (Tree.split
          (Tree.witness (-96 / 25) true)
          (Tree.witness (-157 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 5) false)
            (Tree.witness (23 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 11) true)
                (Tree.split
                  (Tree.witness (17 / 48) false)
                  (Tree.witness (192 / 19) false)))
              (Tree.witness (-64 / 13) true))
            (Tree.split
              (Tree.witness (71 / 192) false)
              (Tree.split
                (Tree.witness (-163 / 192) true)
                (Tree.witness (1 / 3) false)))))
        (Tree.split
          (Tree.witness (32 / 3) false)
          (Tree.split
            (Tree.witness (192 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 96) false)
                    (Tree.witness (-27 / 32) true))
                  (Tree.split
                    (Tree.witness (25 / 64) false)
                    (Tree.witness (-79 / 96) true)))
                (Tree.witness (11 / 32) false))
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.witness (64 / 7) false)))))))
    (Tree.split
      (Tree.witness (-175 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 19) false)
          (Tree.witness (-192 / 37) true))
        (Tree.witness (-64 / 13) true))))

private theorem cover2RLRLLRLL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover2RLRLLRLLTree (by decide +kernel)

private def cover2RLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-185 / 192) true)
      (Tree.split
        (Tree.witness (1 / 3) false)
        (Tree.split
          (Tree.witness (1 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 32) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (59 / 192) false)))
            (Tree.witness (61 / 192) false)))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 48) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (96 / 11) false)))
            (Tree.split
              (Tree.witness (9 / 32) false)
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (5 / 16) false))
              (Tree.witness (-96 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (25 / 96) false))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 7) false)
            (Tree.split
              (Tree.witness (11 / 32) false)
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (67 / 192) false)
                  (Tree.witness (96 / 11) false)))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))))))

private theorem cover2RLRLLRLR : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover2RLRLLRLRTree (by decide +kernel)


private theorem cover2RLRLLRL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RLRLLRLL) (hr.symm ▸ cover2RLRLLRLR)

private def cover2RLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-43 / 48) true)
        (Tree.split
          (Tree.witness (-149 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.split
                  (Tree.witness (-27 / 32) true)
                  (Tree.witness (64 / 7) false)))
              (Tree.witness (-25 / 32) true))
            (Tree.witness (-53 / 64) true))))
      (Tree.split
        (Tree.witness (-187 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-191 / 192) true)
                  (Tree.witness (-6) true))
                (Tree.witness (-16 / 3) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.witness (-192 / 35) true))
              (Tree.witness (-31 / 32) true)))
          (Tree.split
            (Tree.witness (-192 / 35) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 48) true)
                (Tree.witness (-16 / 3) true))
              (Tree.witness (-1) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 8) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (21 / 64) false)))
              (Tree.split
                (Tree.witness (61 / 192) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (9 / 32) false))))
            (Tree.witness (-173 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 32) true)
                  (Tree.witness (65 / 192) false))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 16) false)
                      (Tree.witness (-61 / 64) true))
                    (Tree.split
                      (Tree.witness (1 / 3) false)
                      (Tree.witness (-23 / 24) true)))))
              (Tree.split
                (Tree.witness (51 / 64) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (5 / 16) false))))
            (Tree.witness (-15 / 16) true))))
      (Tree.witness (-181 / 192) true)))

private theorem cover2RLRLLRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover2RLRLLRRTree (by decide +kernel)


private theorem cover2RLRLLR : Exterior true false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2RLRLLRL) (hr.symm ▸ cover2RLRLLRR)


private theorem cover2RLRLL : Exterior true false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2RLRLLL) (hr.symm ▸ cover2RLRLLR)

private def cover2RLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 24) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 24) false)
                (Tree.witness (48 / 7) false))
              (Tree.witness (19 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 96) false)
                (Tree.split
                  (Tree.witness (-192 / 37) true)
                  (Tree.witness (25000000 / 5300587) false)))
              (Tree.witness (31 / 96) false)))
          (Tree.split
            (Tree.witness (192 / 31) false)
            (Tree.split
              (Tree.witness (32 / 5) false)
              (Tree.split
                (Tree.witness (13 / 48) false)
                (Tree.witness (6) false)))))
        (Tree.witness (49 / 192) false)))
    (Tree.witness (13 / 48) false))

private theorem cover2RLRLRLL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover2RLRLRLLTree (by decide +kernel)

private def cover2RLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 3) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (7 / 24) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover2RLRLRLRLL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover2RLRLRLRLLTree (by decide +kernel)

private def cover2RLRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 31) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-96 / 13) true))
        (Tree.split
          (Tree.witness (5 / 16) false)
          (Tree.witness (-96 / 13) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-192 / 29) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 9) true)
                (Tree.witness (-155 / 192) true))
              (Tree.witness (-25 / 32) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-64 / 9) true)
            (Tree.split
              (Tree.witness (-8) true)
              (Tree.split
                (Tree.witness (-8) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-48 / 5) true))))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-6) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (192 / 25) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (64 / 11) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 16) false)
              (Tree.split
                (Tree.witness (7 / 24) false)
                (Tree.witness (-53 / 64) true)))
            (Tree.witness (-31 / 48) true))
          (Tree.split
            (Tree.witness (-192 / 31) true)
            (Tree.split
              (Tree.witness (-8) true)
              (Tree.witness (25000000 / 5300587) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-6) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-48 / 7) true)))
              (Tree.split
                (Tree.witness (-6) true)
                (Tree.witness (-73 / 96) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-79 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 25) true)
              (Tree.split
                (Tree.witness (-48 / 7) true)
                (Tree.witness (-15 / 16) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-48 / 5) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-8) true)))
                (Tree.witness (-85 / 96) true))))))))

private theorem cover2RLRLRLRLRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover2RLRLRLRLRLTree (by decide +kernel)

private def cover2RLRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (49 / 192) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (15 / 64) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover2RLRLRLRLRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover2RLRLRLRLRRTree (by decide +kernel)


private theorem cover2RLRLRLRLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover2RLRLRLRLRL) (hr.symm ▸ cover2RLRLRLRLRR)


private theorem cover2RLRLRLRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RLRLRLRLL) (hr.symm ▸ cover2RLRLRLRLR)

private def cover2RLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (19 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (61 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 96) false)
              (Tree.split
                (Tree.witness (-192 / 97) false)
                (Tree.split
                  (Tree.witness (-64 / 7) true)
                  (Tree.split
                    (Tree.witness (13 / 48) false)
                    (Tree.split
                      (Tree.witness (-192 / 17) true)
                      (Tree.witness (53 / 192) false))))))
            (Tree.split
              (Tree.witness (9 / 32) false)
              (Tree.split
                (Tree.witness (-96 / 47) false)
                (Tree.witness (17 / 64) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 96) false)
              (Tree.split
                (Tree.witness (-192 / 25) true)
                (Tree.witness (23 / 96) false)))
            (Tree.witness (49 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.witness (-55 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 23) true)
                    (Tree.witness (-31 / 32) true))
                  (Tree.witness (-61 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 64) false)
                    (Tree.witness (-43 / 48) true))
                  (Tree.split
                    (Tree.witness (9 / 32) false)
                    (Tree.witness (-61 / 64) true)))))
            (Tree.split
              (Tree.witness (53 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 11) false)
                  (Tree.witness (-1) true))
                (Tree.witness (49 / 192) false))))))
      (Tree.witness (13 / 48) false)))

private theorem cover2RLRLRLRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover2RLRLRLRRTree (by decide +kernel)


private theorem cover2RLRLRLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RLRLRLRL) (hr.symm ▸ cover2RLRLRLRR)


private theorem cover2RLRLRL : Exterior true false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RLRLRLL) (hr.symm ▸ cover2RLRLRLR)

private def cover2RLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (65 / 192) false)
          (Tree.split
            (Tree.witness (1 / 3) false)
            (Tree.split
              (Tree.witness (64 / 9) false)
              (Tree.witness (29 / 96) false))))
        (Tree.witness (17 / 64) false))
      (Tree.witness (96 / 19) false))
    (Tree.split
      (Tree.witness (13 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 96) false)
          (Tree.split
            (Tree.witness (59 / 192) false)
            (Tree.split
              (Tree.witness (32 / 5) false)
              (Tree.witness (13 / 48) false))))
        (Tree.witness (5 / 24) false))))

private theorem cover2RLRLRRL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover2RLRLRRLTree (by decide +kernel)

private def cover2RLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-47 / 64) true)
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-155 / 192) true)
                  (Tree.split
                    (Tree.witness (21 / 64) false)
                    (Tree.witness (-161 / 192) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-155 / 192) true)))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 16) false)
                    (Tree.witness (-41 / 48) true))
                  (Tree.split
                    (Tree.witness (96 / 13) false)
                    (Tree.witness (-83 / 96) true)))
                (Tree.witness (55 / 192) false))
              (Tree.witness (6) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-6) true)
                    (Tree.witness (-51 / 64) true))
                  (Tree.witness (64 / 9) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-169 / 192) true)
              (Tree.split
                (Tree.witness (-5 / 6) true)
                (Tree.witness (-5 / 6) true)))))
        (Tree.split
          (Tree.witness (192 / 31) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.witness (25000000 / 5300587) false))
            (Tree.split
              (Tree.witness (-57 / 64) true)
              (Tree.split
                (Tree.witness (-181 / 192) true)
                (Tree.witness (25000000 / 5300587) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) false)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) false)
          (Tree.witness (-151 / 192) true)))))

private theorem cover2RLRLRRRL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover2RLRLRRRLTree (by decide +kernel)

private def cover2RLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (65 / 192) false)
        (Tree.split
          (Tree.witness (7 / 24) false)
          (Tree.witness (-149 / 192) true)))
      (Tree.witness (-71 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 24) false)
              (Tree.split
                (Tree.witness (-8) true)
                (Tree.witness (13 / 48) false)))
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 48) false)
                  (Tree.split
                    (Tree.witness (25 / 96) false)
                    (Tree.witness (-1) true)))
                (Tree.witness (7 / 32) false))))
          (Tree.split
            (Tree.witness (-29 / 32) true)
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (53 / 192) false)
                  (Tree.witness (-187 / 192) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (53 / 192) false)
                    (Tree.witness (-175 / 192) true))
                  (Tree.split
                    (Tree.witness (19 / 64) false)
                    (Tree.witness (-29 / 32) true)))
                (Tree.witness (49 / 192) false))
              (Tree.witness (6) false))
            (Tree.split
              (Tree.witness (13 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 32) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true))
                (Tree.witness (25000000 / 5300587) false))))
          (Tree.witness (-59 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 24) false)
          (Tree.split
            (Tree.witness (-173 / 192) true)
            (Tree.witness (41 / 192) false)))
        (Tree.split
          (Tree.witness (11 / 48) false)
          (Tree.witness (-175 / 192) true)))))

private theorem cover2RLRLRRRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover2RLRLRRRRTree (by decide +kernel)


private theorem cover2RLRLRRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RLRLRRRL) (hr.symm ▸ cover2RLRLRRRR)


private theorem cover2RLRLRR : Exterior true false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RLRLRRL) (hr.symm ▸ cover2RLRLRRR)


private theorem cover2RLRLR : Exterior true false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2RLRLRL) (hr.symm ▸ cover2RLRLRR)


private theorem cover2RLRL : Exterior true false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover2RLRLL) (hr.symm ▸ cover2RLRLR)

public theorem cover2RLRL_checked : Exterior true false true (⟨(0), (1), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := cover2RLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (15679283 / 100000000) false)))
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-50000000 / 38852541) false))
                          (Tree.witness (25000000 / 5300587) true))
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
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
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
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLRLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))))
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
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.witness (-60607241 / 100000000) true))
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (-192 / 149) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 149) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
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
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))))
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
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
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (192 / 41) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-192 / 149) false))
    (Tree.witness (192 / 41) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-192 / 149) false))
          (Tree.witness (192 / 41) true))
        (Tree.split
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
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (-192 / 149) false)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-192 / 149) false))
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (192 / 41) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRLRTree : Tree :=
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
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true))))
    (Tree.split
      (Tree.witness (-192 / 149) false)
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
              (Tree.witness (-192 / 149) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (1053 / 2048), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (1053 / 2048), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (192 / 41) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-785 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-785 / 2048), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))))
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
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))))
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 149) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLL_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLLLTree : Tree :=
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
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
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
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-64 / 49) false))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (29 / 192) false)))))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.witness (-13 / 48) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLRTree : Tree :=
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
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-13 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (29 / 192) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-119 / 192) true)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-5 / 8) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLL_checked : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRLLRLLL
private def cover5LLRRRRRRRLRLLLRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-61 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRRRRL
private def cover5LLRRRRRRRLRLLLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-65 / 192) true))
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRRLLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRLLLLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-21 / 64) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-7 / 24) true))))

private theorem cover5LLRRRRRRRLRLLLRRLLLLLRLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRLLLLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRLLLLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.witness (-29 / 48) true))))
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
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-31 / 96) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-5 / 16) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (9 / 64) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-61 / 192) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRRLLLLLRLLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRRLLLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRLLLLLRLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRRLLLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-61 / 192) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25 / 192) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRRLLLLLRLLLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRLLLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRLLLLLRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRRLLLLLRLLRTree : Tree :=
  (Tree.witness (-61 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRRLLLLLRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRLLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRLLLLLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRRLLLLLRLRTree : Tree :=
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-29 / 96) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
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
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-29 / 96) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-9 / 32) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (7 / 48) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (1 / 8) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRRLLLLLRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRRLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRLLLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-67 / 192) true)
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-37 / 96) true)))))
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-3 / 8) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-5 / 16) true)))))
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 48) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-21 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.witness (-192 / 71) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-21 / 64) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-61 / 192) true))))))))

private theorem cover5LLRRRRRRRLRLLLRRLLLLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRLLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRRLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1 / 3) true))
        (Tree.witness (13 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-11 / 32) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (25 / 192) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-35 / 96) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.witness (23 / 192) false)))
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (25 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-17 / 48) true))
                  (Tree.witness (1 / 8) false))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1 / 3) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (1 / 8) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (23 / 192) false))))))

private theorem cover5LLRRRRRRRLRLLLRRLLLLR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRLLLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRRLLLRTree : Tree :=
  (Tree.witness (-11 / 32) true)

private theorem cover5LLRRRRRRRLRLLLRRLLLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRLLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (25 / 192) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-55 / 192) true)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-60607241 / 100000000) true)
                                (Tree.witness (-1638027 / 6250000) true))
                              (Tree.split
                                (Tree.witness (-60607241 / 100000000) true)
                                (Tree.witness (-1638027 / 6250000) true)))))
                        (Tree.witness (9 / 64) false))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 71) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-5 / 16) true))
                    (Tree.split
                      (Tree.witness (-96 / 35) true)
                      (Tree.witness (-29 / 96) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-5 / 16) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-59 / 192) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-19 / 64) true)
                        (Tree.witness (15679283 / 100000000) false))))))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (25 / 192) false))))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (1 / 8) false))

private theorem cover5LLRRRRRRRLRLLLRRLLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRRLLRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRLLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-192 / 71) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-23 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 35) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.witness (-64 / 23) true)))
        (Tree.split
          (Tree.witness (-96 / 35) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.split
                      (Tree.witness (-61 / 192) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-64 / 23) true))))
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (11 / 96) false))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-25 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.witness (-64 / 23) true)))
                  (Tree.witness (11 / 96) false))
                (Tree.witness (-23 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 35) true)
                (Tree.witness (-13 / 32) true))
              (Tree.witness (-48 / 17) true)))))))

private theorem cover5LLRRRRRRRLRLLLRRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRRLR)

public theorem cover5LLRRRRRRRLRLLLRRL_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRRL

end CFM.Six.PhaseCover
