module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.witness (-192 / 137) false))
          (Tree.witness (192 / 167) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.split
                (Tree.witness (185 / 192) false)
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.witness (-96 / 67) false))))
            (Tree.witness (-48 / 35) false))
          (Tree.split
            (Tree.witness (96 / 77) false)
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.witness (1) false)))))
      (Tree.split
        (Tree.witness (192 / 143) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 139) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.witness (48 / 31) false))
              (Tree.witness (-3 / 2) false)))
          (Tree.split
            (Tree.witness (64 / 45) false)
            (Tree.split
              (Tree.witness (96 / 71) false)
              (Tree.witness (32 / 25) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (47 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (191 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (157 / 192) false)
                (Tree.witness (-16 / 11) false))
              (Tree.witness (155 / 192) false)))
          (Tree.witness (161 / 192) false)))
      (Tree.split
        (Tree.witness (192 / 175) false)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 43) false)
            (Tree.split
              (Tree.witness (-8 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 32) false)
                  (Tree.split
                    (Tree.witness (-192 / 121) false)
                    (Tree.witness (161 / 192) false)))
                (Tree.split
                  (Tree.witness (95 / 96) false)
                  (Tree.split
                    (Tree.witness (-48 / 29) false)
                    (Tree.witness (175 / 192) false))))))
          (Tree.witness (185 / 192) false)))))

private theorem cover3LRLLRLLL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover3LRLLRLLLTree (by decide +kernel)

private def cover3LRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.witness (-155 / 192) true))
        (Tree.witness (-151 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 11) false)
          (Tree.split
            (Tree.witness (-96 / 29) true)
            (Tree.witness (-3 / 2) false)))
        (Tree.split
          (Tree.witness (-64 / 45) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 32) true)
                (Tree.split
                  (Tree.witness (-192 / 55) true)
                  (Tree.split
                    (Tree.witness (-64 / 45) false)
                    (Tree.split
                      (Tree.witness (192 / 133) false)
                      (Tree.witness (-79 / 96) true)))))
              (Tree.witness (-192 / 125) false))
            (Tree.witness (-53 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.witness (19 / 24) false))
            (Tree.split
              (Tree.witness (-161 / 192) true)
              (Tree.split
                (Tree.witness (3 / 4) false)
                (Tree.witness (-192 / 131) false))))
          (Tree.split
            (Tree.witness (151 / 192) false)
            (Tree.witness (-27 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 139) false)
              (Tree.witness (149 / 192) false))
            (Tree.witness (-96 / 65) false))
          (Tree.split
            (Tree.witness (37 / 48) false)
            (Tree.witness (-83 / 96) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-4) true)
          (Tree.split
            (Tree.witness (32 / 29) false)
            (Tree.split
              (Tree.witness (-192 / 125) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 31) false)
                    (Tree.witness (-59 / 64) true))
                  (Tree.witness (-192 / 121) false))
                (Tree.witness (-48 / 29) false)))))
        (Tree.split
          (Tree.witness (-96 / 61) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 5) false)
              (Tree.witness (163 / 192) false))
            (Tree.witness (-192 / 121) false))))))

private theorem cover3LRLLRLLR : Exterior true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover3LRLLRLLRTree (by decide +kernel)


private theorem cover3LRLLRLL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRLLRLLL) (hr.symm ▸ cover3LRLLRLLR)

private def cover3LRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (169 / 192) false)
      (Tree.witness (192 / 169) false))
    (Tree.witness (7 / 8) false))

private theorem cover3LRLLRLRL : Exterior true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover3LRLLRLRLTree (by decide +kernel)

private def cover3LRLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-79 / 96) true)
      (Tree.witness (17 / 24) false))
    (Tree.witness (-53 / 64) true))

private theorem cover3LRLLRLRRLL : Exterior true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover3LRLLRLRRLLTree (by decide +kernel)

private def cover3LRLLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 19) true)
        (Tree.witness (192 / 161) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-167 / 192) true)
          (Tree.split
            (Tree.witness (-192 / 55) true)
            (Tree.witness (-5 / 6) true)))
        (Tree.witness (-7 / 8) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 19) true)
        (Tree.witness (175 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 48) true)
          (Tree.split
            (Tree.witness (-32 / 9) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 9) true)
                (Tree.witness (-57 / 64) true))
              (Tree.witness (127 / 192) false))))
        (Tree.split
          (Tree.witness (-173 / 192) true)
          (Tree.split
            (Tree.witness (-192 / 55) true)
            (Tree.witness (-167 / 192) true))))))

private theorem cover3LRLLRLRRLRL : Exterior true false false (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover3LRLLRLRRLRLTree (by decide +kernel)

private def cover3LRLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 96) true)
              (Tree.split
                (Tree.witness (8 / 7) false)
                (Tree.witness (-41 / 48) true)))
            (Tree.witness (-53 / 64) true))
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 137) false)
                (Tree.witness (-5 / 6) true))
              (Tree.split
                (Tree.witness (48 / 13) true)
                (Tree.witness (-157 / 192) true)))))
        (Tree.split
          (Tree.witness (-161 / 192) true)
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.witness (4 / 3) false)
                (Tree.witness (-167 / 192) true))
              (Tree.split
                (Tree.witness (61 / 64) false)
                (Tree.witness (-7 / 8) true))))))
      (Tree.witness (-55 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 9) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (67 / 96) false)
                    (Tree.witness (192 / 137) false))
                  (Tree.split
                    (Tree.witness (-5 / 6) true)
                    (Tree.witness (48 / 35) false))))
              (Tree.split
                (Tree.witness (48 / 13) true)
                (Tree.witness (131 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-27 / 32) true)
                    (Tree.witness (48 / 13) true))
                  (Tree.witness (-5 / 6) true)))
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.witness (21 / 32) false)))))
        (Tree.split
          (Tree.witness (45 / 64) false)
          (Tree.split
            (Tree.witness (155 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (157 / 192) false)
                (Tree.witness (-83 / 96) true))
              (Tree.witness (137 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-169 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-163 / 192) true)
              (Tree.witness (61 / 96) false))
            (Tree.witness (-83 / 96) true)))
        (Tree.witness (-57 / 64) true))))

private theorem cover3LRLLRLRRLRR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover3LRLLRLRRLRRTree (by decide +kernel)


private theorem cover3LRLLRLRRLR : Exterior true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3LRLLRLRRLRL) (hr.symm ▸ cover3LRLLRLRRLRR)


private theorem cover3LRLLRLRRL : Exterior true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LRLLRLRRLL) (hr.symm ▸ cover3LRLLRLRRLR)

private def cover3LRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (139 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (41 / 48) false)
          (Tree.witness (-175 / 192) true))
        (Tree.witness (145 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (83 / 96) false)
          (Tree.witness (-89 / 96) true))
        (Tree.witness (35 / 48) false))))

private theorem cover3LRLLRLRRR : Exterior true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover3LRLLRLRRRTree (by decide +kernel)


private theorem cover3LRLLRLRR : Exterior true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LRLLRLRRL) (hr.symm ▸ cover3LRLLRLRRR)


private theorem cover3LRLLRLR : Exterior true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LRLLRLRL) (hr.symm ▸ cover3LRLLRLRR)


private theorem cover3LRLLRL : Exterior true false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LRLLRLL) (hr.symm ▸ cover3LRLLRLR)

public theorem cover3LRLLRL_checked : Exterior true false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := cover3LRLLRL
private def cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.witness (31 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 6) false)
                      (Tree.witness (-192 / 79) true))
                    (Tree.witness (16 / 3) true))
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (192 / 35) true)))))
        (Tree.witness (31 / 192) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-25 / 96) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (13 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (13 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 13) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-192 / 77) true))
        (Tree.witness (-192 / 79) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 35) true)
                  (Tree.witness (-37 / 64) true))
                (Tree.witness (-55 / 96) true))
              (Tree.witness (-37 / 64) true))
            (Tree.witness (16 / 3) true))
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (-32 / 13) true))
                (Tree.witness (16 / 3) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-109 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (31 / 192) false)))
                (Tree.witness (192 / 37) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 13) true)
                (Tree.witness (-109 / 192) true))
              (Tree.witness (-55 / 96) true)))
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.split
                (Tree.witness (-32 / 13) true)
                (Tree.witness (-37 / 64) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-192 / 77) true)))
              (Tree.witness (31 / 192) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-32 / 13) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (-109 / 192) true))
                (Tree.witness (16 / 3) true))
              (Tree.witness (-9 / 16) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-7 / 12) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (5 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (5 / 32)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 64) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-109 / 192) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-113 / 192) true))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (5 / 32), (3 / 16)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (5 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 77) true)
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.witness (-192 / 77) true)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 77) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-192 / 77) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 77) true))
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
                  (Tree.witness (-192 / 77) true)
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-48 / 19) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (13 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (16 / 3) true)
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.witness (16 / 3) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (13 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (13 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.witness (192 / 35) true)))
          (Tree.witness (-37 / 64) true))
        (Tree.witness (16 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.witness (31 / 192) false))
          (Tree.witness (-115 / 192) true))
        (Tree.witness (-115 / 192) true)))
    (Tree.split
      (Tree.witness (16 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-7 / 12) true))
                  (Tree.witness (-7 / 12) true))
                (Tree.witness (-7 / 12) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (16 / 3) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (192 / 37) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (1 / 6) false))
                  (Tree.witness (-113 / 192) true))
                (Tree.witness (-7 / 12) true))
              (Tree.witness (-113 / 192) true)))
          (Tree.witness (31 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 35) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-19 / 32) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (5 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (5 / 32)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 37) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-113 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-7 / 12) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-55 / 96) true))))))
                (Tree.witness (16 / 3) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.witness (1 / 6) false))
                  (Tree.witness (-192 / 77) true))
                (Tree.witness (192 / 37) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-48 / 19) true)
                        (Tree.witness (31 / 192) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 32) true)
                      (Tree.witness (192 / 37) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (192 / 37) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (-37 / 64) true))
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (-19 / 32) true)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 37) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.witness (31 / 192) false))))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (16 / 3) true)
        (Tree.split
          (Tree.witness (192 / 37) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (192 / 37) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (5 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (3 / 8), (13 / 32), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (13 / 32), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (13 / 32), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (13 / 32), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-109 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (31 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (192 / 37) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.witness (-9 / 32) true))))
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-113 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-113 / 192) true))
              (Tree.witness (-7 / 12) true))))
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
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-7 / 12) true)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (96 / 19) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-64 / 25) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (31 / 192) false)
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (96 / 19) true))
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (96 / 19) true)
                              (Tree.witness (15679283 / 100000000) false))))))
                    (Tree.witness (31 / 192) false)))
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 6) false)
                          (Tree.witness (16 / 3) true))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (192 / 37) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (96 / 19) true)
                        (Tree.witness (15679283 / 100000000) false))))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRRLLRRTree : Tree :=
  (Tree.split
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
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 192) true)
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
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRRLLR)

public theorem cover5LLRRRRRLLLRLRRLLLRRRRLL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRRRRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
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
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLRLTree : Tree :=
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-192 / 149) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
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
                        (Tree.witness (-192 / 149) false))))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 38852541) false))))))
            (Tree.witness (-50000000 / 38852541) false)))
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
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-50000000 / 38852541) false)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (15679283 / 100000000) false)))))))
      (Tree.witness (-1638027 / 6250000) true))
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
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
          (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLRTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRLTree : Tree :=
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
                (Tree.witness (-50000000 / 38852541) false)))))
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
                (Tree.witness (-50000000 / 38852541) false))))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRLTree : Tree :=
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
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLLLTree : Tree :=
  (Tree.split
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
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLLRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))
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
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-1638027 / 6250000) true)))))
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
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (5 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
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
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRRTree : Tree :=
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
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRRTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (65 / 256), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (-119 / 192) true)))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-5 / 8) true)))
          (Tree.witness (29 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-5 / 8) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-5 / 8) true)))
    (Tree.witness (7 / 48) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (29 / 192) false)))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-17 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (29 / 192) false)))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (29 / 192) false)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (29 / 192) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (137 / 256), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (137 / 256), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-64 / 49) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-64 / 49) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (29 / 192) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-64 / 49) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-119 / 192) true)))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (32 / 7) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-119 / 192) true))))
        (Tree.witness (-64 / 49) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLLL : Exterior false true false (⟨(-11 / 64), (-87 / 512), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-87 / 512), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-5 / 8) true)))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-119 / 192) true)))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-119 / 192) true))))
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-64 / 49) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-5 / 8) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true))))
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (29 / 192) false)))
              (Tree.witness (32 / 7) true))
            (Tree.witness (29 / 192) false))))
      (Tree.split
        (Tree.witness (-119 / 192) true)
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-5 / 8) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLLR : Exterior false true false (⟨(-87 / 512), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-87 / 512), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) 0 = (⟨(-11 / 64), (-87 / 512), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) 0 = (⟨(-87 / 512), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 64) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-119 / 192) true))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (75 / 256), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (75 / 256), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (75 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (75 / 256), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-64 / 49) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (29 / 192) false))))))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-64 / 49) false)))
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-119 / 192) true)))
            (Tree.witness (7 / 48) false)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.witness (-17 / 64) true)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-17 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (161 / 256), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (161 / 256), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (161 / 256), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (137 / 256), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (137 / 256), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.witness (29 / 192) false))
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (137 / 256), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (137 / 256), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-64 / 49) false)))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-5 / 8) true))
        (Tree.witness (-5 / 8) true)))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (29 / 192) false))))
          (Tree.witness (-64 / 49) false))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-119 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.witness (-5 / 8) true))
        (Tree.witness (-119 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (-5 / 8) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true)))
              (Tree.witness (-17 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-17 / 64) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 8) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (29 / 192) false)))
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.split
                        (Tree.witness (-5 / 8) true)
                        (Tree.witness (32 / 7) true)))))
                (Tree.witness (29 / 192) false))
              (Tree.witness (-17 / 64) true))))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (161 / 256), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (161 / 256), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (5 / 8), (161 / 256), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (161 / 256), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (137 / 256), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (137 / 256), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.witness (-13 / 48) true))
      (Tree.witness (7 / 48) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-119 / 192) true))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-5 / 8) true)))
          (Tree.witness (-119 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (29 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-13 / 48) true))
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (29 / 192) false))))
          (Tree.witness (7 / 48) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.witness (32 / 7) true))
      (Tree.witness (29 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 8) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (29 / 192) false))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-5 / 8) true))))
      (Tree.split
        (Tree.witness (-5 / 8) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (7 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (32 / 7) true))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-119 / 192) true))))
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (7 / 48) false)))))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (32 / 7) true)))))
          (Tree.witness (29 / 192) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (29 / 192) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (29 / 192) false)))
      (Tree.witness (7 / 48) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-64 / 49) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (29 / 192) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-64 / 49) false))
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (-64 / 49) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (29 / 192) false))
                  (Tree.witness (32 / 7) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (29 / 192) false)))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (29 / 192) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (7 / 48) false)))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (32 / 7) true))
                    (Tree.witness (29 / 192) false)))
                (Tree.witness (29 / 192) false))))
          (Tree.witness (7 / 48) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRRTree : Tree :=
  (Tree.witness (7 / 48) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLLTree : Tree :=
  (Tree.witness (-5 / 8) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-64 / 49) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-119 / 192) true)))
                (Tree.witness (-64 / 49) false))))))
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-5 / 8) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-64 / 49) false))))))
    (Tree.witness (-48 / 37) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 8) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-64 / 49) false))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-5 / 8) true)))))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-119 / 192) true))))
      (Tree.split
        (Tree.witness (-119 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (32 / 7) true))))
                (Tree.witness (-64 / 49) false))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-64 / 49) false))
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (32 / 7) true))
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-119 / 192) true))))
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-64 / 49) false)))
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.split
                            (Tree.witness (-5 / 8) true)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-5 / 8) true))))))
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-5 / 8) true))))
              (Tree.witness (-5 / 8) true))))))
    (Tree.witness (-64 / 49) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-91 / 256), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-91 / 256), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-13 / 48) true)))
                (Tree.witness (-5 / 8) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true))))
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-5 / 8) true))))))
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-119 / 192) true)))))
      (Tree.witness (-119 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 8) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-5 / 8) true))))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-121 / 192) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRLTree : Tree :=
  (Tree.witness (-64 / 49) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-64 / 49) false)))))
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (29 / 192) false))))
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-17 / 64) true)
                          (Tree.witness (-64 / 49) false)))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-17 / 64) true)
                          (Tree.witness (-119 / 192) true)))))
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (29 / 192) false))))
                (Tree.witness (-64 / 49) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.witness (-64 / 49) false))
                        (Tree.witness (32 / 7) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-119 / 192) true)
                            (Tree.witness (29 / 192) false))
                          (Tree.witness (-5 / 8) true))
                        (Tree.witness (-5 / 8) true))))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.witness (-119 / 192) true)))
                      (Tree.witness (29 / 192) false))))
                (Tree.witness (-119 / 192) true)))))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-64 / 49) false))))))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-5 / 8) true)))
                  (Tree.witness (7 / 48) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-5 / 8) true)))
        (Tree.witness (29 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-5 / 8) true)))
        (Tree.witness (7 / 48) false))
      (Tree.witness (-121 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 8) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (32 / 7) true))))
          (Tree.witness (192 / 41) true))))
    (Tree.split
      (Tree.witness (29 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (29 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (29 / 192) false)))
                    (Tree.witness (32 / 7) true))
                  (Tree.witness (29 / 192) false)))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.witness (-121 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-5 / 8) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-121 / 192) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (32 / 7) true))
                  (Tree.witness (-119 / 192) true)))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-5 / 8) true)))))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-5 / 8) true))
        (Tree.witness (-121 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLL_checked : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLL

end CFM.Six.PhaseCover
