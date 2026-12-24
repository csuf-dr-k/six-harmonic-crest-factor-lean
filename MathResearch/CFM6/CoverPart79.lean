module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 48) true)
          (Tree.split
            (Tree.witness (-6) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 49) true)
                  (Tree.witness (-13 / 192) true))
                (Tree.witness (-127 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.witness (-13 / 192) true))
                (Tree.witness (-67 / 96) true)))))
        (Tree.witness (-3 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 192) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-65 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-192 / 41) true)
                      (Tree.witness (-11 / 192) true)))
                  (Tree.witness (-13 / 192) true)))
              (Tree.split
                (Tree.witness (-5 / 96) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1 / 16) true))))
            (Tree.witness (-3 / 64) true)))
        (Tree.witness (-13 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-5 / 96) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-11 / 16) true)))
        (Tree.witness (-7 / 192) true))))

private theorem cover3LLRLLLLLLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover3LLRLLLLLLLTree (by decide +kernel)

private def cover3LLRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-7 / 96) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (-3 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-5 / 64) true))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 192) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (-1 / 12) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 96) true)
                (Tree.witness (-3 / 4) true))
              (Tree.split
                (Tree.witness (-11 / 96) true)
                (Tree.witness (-37 / 48) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-7 / 96) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (-19 / 192) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.split
            (Tree.witness (-1 / 12) true)
            (Tree.witness (-145 / 192) true))))))

private theorem cover3LLRLLLLLLR : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover3LLRLLLLLLRTree (by decide +kernel)


private theorem cover3LLRLLLLLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRLLLLLLL) (hr.symm ▸ cover3LLRLLLLLLR)

private def cover3LLRLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 7) true)
          (Tree.split
            (Tree.witness (-96 / 23) true)
            (Tree.split
              (Tree.witness (-17 / 192) true)
              (Tree.witness (-32 / 7) true))))
        (Tree.witness (-64 / 13) true))
      (Tree.split
        (Tree.witness (-17 / 192) true)
        (Tree.witness (-6) true)))
    (Tree.split
      (Tree.witness (-64 / 13) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 35) true)
          (Tree.witness (-7 / 96) true))
        (Tree.witness (-192 / 35) true))))

private theorem cover3LLRLLLLLRLL : Exterior true false false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover3LLRLLLLLRLLTree (by decide +kernel)

private def cover3LLRLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 35) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 192) true)
                    (Tree.witness (17 / 64) false))
                  (Tree.witness (-7 / 96) true))
                (Tree.witness (-96 / 17) true))
              (Tree.witness (-1 / 12) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 37) true)
                  (Tree.split
                    (Tree.witness (-192 / 37) true)
                    (Tree.witness (-125 / 192) true)))
                (Tree.witness (-192 / 37) true))
              (Tree.split
                (Tree.witness (-13 / 192) true)
                (Tree.witness (-96 / 17) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 96) true)
                (Tree.witness (-32 / 7) true))
              (Tree.witness (-3 / 32) true)))
          (Tree.split
            (Tree.witness (-17 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 192) true)
                    (Tree.witness (-131 / 192) true))
                  (Tree.witness (-131 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 19) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-5 / 64) true)
                          (Tree.witness (43 / 48) false))
                        (Tree.witness (-3 / 32) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-65 / 96) true)
                          (Tree.witness (43 / 48) false))
                        (Tree.witness (-5 / 64) true))))
                  (Tree.split
                    (Tree.witness (-17 / 192) true)
                    (Tree.split
                      (Tree.witness (-19 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-67 / 96) true)
                          (Tree.witness (7 / 8) false))
                        (Tree.witness (-5 / 48) true))))))
              (Tree.witness (-3 / 32) true)))))
      (Tree.split
        (Tree.witness (-192 / 35) true)
        (Tree.split
          (Tree.witness (-192 / 35) true)
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 48) false)
              (Tree.witness (-3 / 32) true))
            (Tree.split
              (Tree.witness (29 / 32) false)
              (Tree.witness (-48 / 7) true))))))
    (Tree.split
      (Tree.witness (-3 / 32) true)
      (Tree.split
        (Tree.witness (-32 / 5) true)
        (Tree.witness (-11 / 96) true))))

private theorem cover3LLRLLLLLRLRL : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover3LLRLLLLLRLRLTree (by decide +kernel)

private def cover3LLRLLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-96 / 19) true))
              (Tree.witness (-192 / 31) true))
            (Tree.witness (-6) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 5) true)
                  (Tree.witness (-65 / 96) true))
                (Tree.witness (-32 / 7) true))
              (Tree.witness (-7 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (-24 / 5) true))
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (-192 / 37) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.split
                  (Tree.witness (-96 / 17) true)
                  (Tree.split
                    (Tree.witness (-192 / 37) true)
                    (Tree.witness (-11 / 16) true))))
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.split
                  (Tree.witness (-6) true)
                  (Tree.witness (-3 / 32) true))))
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.split
                  (Tree.witness (-64 / 11) true)
                  (Tree.witness (-67 / 96) true)))))))
      (Tree.witness (-6) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-8) true)
        (Tree.witness (-7 / 96) true))
      (Tree.witness (-96 / 13) true)))

private theorem cover3LLRLLLLLRLRR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover3LLRLLLLLRLRRTree (by decide +kernel)


private theorem cover3LLRLLLLLRLR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LLRLLLLLRLRL) (hr.symm ▸ cover3LLRLLLLLRLRR)


private theorem cover3LLRLLLLLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLRLLLLLRLL) (hr.symm ▸ cover3LLRLLLLLRLR)

private def cover3LLRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 32) true)
        (Tree.witness (-16 / 3) true))
      (Tree.witness (-1 / 8) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 13) true)
          (Tree.witness (-4) true))
        (Tree.witness (-64 / 13) true))
      (Tree.split
        (Tree.witness (-19 / 192) true)
        (Tree.split
          (Tree.witness (-64 / 11) true)
          (Tree.witness (-13 / 96) true)))))

private theorem cover3LLRLLLLLRRL : Exterior true false false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover3LLRLLLLLRRLTree (by decide +kernel)

private def cover3LLRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 8) true)
              (Tree.witness (-192 / 35) true))
            (Tree.split
              (Tree.witness (-25 / 192) true)
              (Tree.split
                (Tree.witness (163 / 192) false)
                (Tree.witness (-13 / 96) true))))
          (Tree.witness (-29 / 192) true)))
      (Tree.witness (-25 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-32 / 7) true))
                (Tree.witness (-5 / 48) true))
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.split
                  (Tree.witness (-71 / 96) true)
                  (Tree.split
                    (Tree.witness (-192 / 35) true)
                    (Tree.witness (-23 / 32) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-65 / 96) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (-19 / 192) true))
              (Tree.witness (-139 / 192) true)))
          (Tree.witness (-96 / 73) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (41 / 48) false)
                (Tree.split
                  (Tree.witness (-11 / 96) true)
                  (Tree.witness (83 / 96) false)))
              (Tree.split
                (Tree.witness (41 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 29) true)
                    (Tree.split
                      (Tree.witness (-96 / 17) true)
                      (Tree.witness (-23 / 32) true)))
                  (Tree.witness (83 / 96) false)))))
          (Tree.split
            (Tree.witness (-192 / 37) true)
            (Tree.split
              (Tree.witness (-13 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (49 / 64) false))
                (Tree.split
                  (Tree.witness (-1 / 8) true)
                  (Tree.split
                    (Tree.witness (13 / 16) false)
                    (Tree.witness (-5 / 32) true))))))))
      (Tree.split
        (Tree.witness (-5 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 96) true)
              (Tree.witness (-64 / 7) true))
            (Tree.split
              (Tree.witness (-13 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 96) true)
                  (Tree.witness (-96 / 13) true))
                (Tree.witness (-13 / 96) true))))
          (Tree.witness (-7 / 48) true)))))

private theorem cover3LLRLLLLLRRR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover3LLRLLLLLRRRTree (by decide +kernel)


private theorem cover3LLRLLLLLRR : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLRLLLLLRRL) (hr.symm ▸ cover3LLRLLLLLRRR)


private theorem cover3LLRLLLLLR : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRLLLLLRL) (hr.symm ▸ cover3LLRLLLLLRR)


private theorem cover3LLRLLLLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRLLLLLL) (hr.symm ▸ cover3LLRLLLLLR)

private def cover3LLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-7 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 192) true)
        (Tree.split
          (Tree.witness (-23 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 192) true)
              (Tree.witness (-192 / 19) true))
            (Tree.witness (-23 / 192) true))))
      (Tree.witness (-25 / 192) true)))

private theorem cover3LLRLLLLR : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover3LLRLLLLRTree (by decide +kernel)


private theorem cover3LLRLLLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRLLLLL) (hr.symm ▸ cover3LLRLLLLR)

private def cover3LLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 64) true)
          (Tree.split
            (Tree.witness (-2 / 3) true)
            (Tree.split
              (Tree.witness (-192 / 25) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 96) true)
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-131 / 192) true)))))
        (Tree.witness (-137 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-23 / 32) true))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-71 / 96) true))

private theorem cover3LLRLLLRLL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover3LLRLLLRLLTree (by decide +kernel)

private def cover3LLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-6) true)
        (Tree.witness (-96 / 13) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (47 / 48) false)
            (Tree.witness (-139 / 192) true))
          (Tree.witness (29 / 32) false))
        (Tree.witness (-48 / 5) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.witness (-96 / 17) true)))
                (Tree.witness (-139 / 192) true))
              (Tree.witness (-137 / 192) true)))
          (Tree.witness (-48 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 13) true)
            (Tree.split
              (Tree.witness (-96 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.witness (-5 / 64) true))
                (Tree.witness (-139 / 192) true))))
          (Tree.witness (-64 / 9) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (59 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 7) true)
            (Tree.witness (-143 / 192) true))
          (Tree.witness (-96 / 11) true)))))

private theorem cover3LLRLLLRLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover3LLRLLLRLRLTree (by decide +kernel)

private def cover3LLRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 41) true)
              (Tree.witness (-47 / 64) true))
            (Tree.witness (-17 / 24) true))
          (Tree.witness (-192 / 145) false))
        (Tree.witness (-6) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-96 / 19) true))
                (Tree.witness (-19 / 192) true))
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.split
                  (Tree.witness (-73 / 96) true)
                  (Tree.witness (-48 / 7) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-143 / 192) true)
                  (Tree.witness (-64 / 11) true))
                (Tree.witness (-5 / 48) true))
              (Tree.witness (-35 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.witness (-32 / 7) true))
                (Tree.witness (-11 / 96) true))
              (Tree.witness (-51 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.witness (-23 / 192) true))
              (Tree.witness (-155 / 192) true))))
        (Tree.witness (-192 / 25) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-49 / 64) true)
        (Tree.split
          (Tree.witness (83 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 35) true)
              (Tree.witness (-25 / 32) true))
            (Tree.witness (-143 / 192) true))))
      (Tree.split
        (Tree.witness (-149 / 192) true)
        (Tree.split
          (Tree.witness (-64 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 13) true)
              (Tree.witness (-157 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 32) true)
                (Tree.split
                  (Tree.witness (-79 / 96) true)
                  (Tree.witness (-64 / 9) true)))
              (Tree.witness (-79 / 96) true)))))))

private theorem cover3LLRLLLRLRRL : Exterior true false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover3LLRLLLRLRRLTree (by decide +kernel)

private def cover3LLRLLLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-35 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 35) true)
          (Tree.split
            (Tree.witness (5 / 6) false)
            (Tree.witness (-192 / 31) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 48) false)
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.witness (41 / 48) false)))
          (Tree.witness (-45 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 35) true)
          (Tree.split
            (Tree.witness (-192 / 137) false)
            (Tree.split
              (Tree.witness (-151 / 192) true)
              (Tree.witness (77 / 96) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 137) false)
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.split
                (Tree.witness (13 / 16) false)
                (Tree.witness (-32 / 23) false))))
          (Tree.witness (-3 / 4) true)))))

private theorem cover3LLRLLLRLRRRLL : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover3LLRLLLRLRRRLLTree (by decide +kernel)

private def cover3LLRLLLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.witness (-5 / 48) true))
          (Tree.witness (-49 / 64) true))
        (Tree.witness (-143 / 192) true))
      (Tree.witness (-151 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 25) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 9) true)
                (Tree.witness (-143 / 192) true))
              (Tree.witness (-48 / 7) true))
            (Tree.split
              (Tree.witness (-11 / 96) true)
              (Tree.witness (-192 / 25) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.witness (-96 / 13) true))
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.witness (-8) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 192) true)
              (Tree.witness (-64 / 11) true))
            (Tree.witness (-7 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.witness (-192 / 29) true))
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.witness (-96 / 13) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 5) true)
                  (Tree.split
                    (Tree.witness (-7 / 48) true)
                    (Tree.witness (-37 / 48) true)))
                (Tree.witness (-29 / 192) true)))
            (Tree.witness (-7 / 48) true))
          (Tree.split
            (Tree.witness (-25 / 32) true)
            (Tree.split
              (Tree.witness (-157 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.witness (-13 / 16) true))))))))

private theorem cover3LLRLLLRLRRRLR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover3LLRLLLRLRRRLRTree (by decide +kernel)


private theorem cover3LLRLLLRLRRRL : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRLLLRLRRRLL) (hr.symm ▸ cover3LLRLLLRLRRRLR)

private def cover3LLRLLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-139 / 192) true)
    (Tree.split
      (Tree.witness (-77 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 7) true)
            (Tree.witness (-37 / 48) true))
          (Tree.witness (-35 / 48) true))
        (Tree.witness (-77 / 96) true))))

private theorem cover3LLRLLLRLRRRR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover3LLRLLLRLRRRRTree (by decide +kernel)


private theorem cover3LLRLLLRLRRR : Exterior true false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRLLLRLRRRL) (hr.symm ▸ cover3LLRLLLRLRRRR)


private theorem cover3LLRLLLRLRR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover3LLRLLLRLRRL) (hr.symm ▸ cover3LLRLLLRLRRR)


private theorem cover3LLRLLLRLR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover3LLRLLLRLRL) (hr.symm ▸ cover3LLRLLLRLRR)


private theorem cover3LLRLLLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRLLLRLL) (hr.symm ▸ cover3LLRLLLRLR)

private def cover3LLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1 / 32) true)
      (Tree.split
        (Tree.witness (-1 / 24) true)
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.witness (-3 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (-73 / 96) true))
            (Tree.split
              (Tree.witness (-17 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 96) true)
                  (Tree.witness (-77 / 96) true))
                (Tree.witness (-37 / 48) true))))
          (Tree.witness (-3 / 32) true))
        (Tree.split
          (Tree.witness (-25 / 32) true)
          (Tree.split
            (Tree.witness (-3 / 4) true)
            (Tree.split
              (Tree.witness (-1 / 12) true)
              (Tree.witness (-155 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-137 / 192) true)
          (Tree.witness (-19 / 192) true))
        (Tree.witness (-149 / 192) true))))

private theorem cover3LLRLLLRRL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover3LLRLLLRRLTree (by decide +kernel)

private def cover3LLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 11) true)
              (Tree.witness (-1 / 12) true))
            (Tree.witness (-192 / 23) true))
          (Tree.split
            (Tree.witness (-3 / 32) true)
            (Tree.witness (-192 / 19) true)))
        (Tree.witness (-64 / 3) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 23) true)
              (Tree.witness (-25 / 192) true)))
          (Tree.witness (-1 / 8) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 64) true)
                  (Tree.witness (-151 / 192) true))
                (Tree.split
                  (Tree.witness (-1 / 12) true)
                  (Tree.witness (-77 / 96) true)))
              (Tree.witness (-157 / 192) true))
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-51 / 64) true)
                      (Tree.witness (-64 / 9) true))
                    (Tree.witness (-1 / 8) true))
                  (Tree.split
                    (Tree.witness (-13 / 16) true)
                    (Tree.split
                      (Tree.witness (-27 / 32) true)
                      (Tree.witness (-192 / 17) true))))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-157 / 192) true)
                      (Tree.witness (-192 / 23) true))
                    (Tree.witness (-13 / 96) true))
                  (Tree.witness (-77 / 96) true)))))
          (Tree.split
            (Tree.witness (-19 / 192) true)
            (Tree.split
              (Tree.witness (-96 / 7) true)
              (Tree.witness (-23 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 96) true)
                  (Tree.witness (-192 / 11) true)))
              (Tree.witness (-9 / 64) true)))
          (Tree.witness (-25 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 48) true)
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 6) true)
                      (Tree.witness (-192 / 13) true))
                    (Tree.witness (-9 / 64) true))
                  (Tree.witness (-5 / 6) true))
                (Tree.witness (-19 / 24) true))))
          (Tree.split
            (Tree.witness (-5 / 48) true)
            (Tree.split
              (Tree.witness (-64 / 3) true)
              (Tree.witness (-13 / 96) true)))))))

private theorem cover3LLRLLLRRR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover3LLRLLLRRRTree (by decide +kernel)


private theorem cover3LLRLLLRR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3LLRLLLRRL) (hr.symm ▸ cover3LLRLLLRRR)


private theorem cover3LLRLLLR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3LLRLLLRL) (hr.symm ▸ cover3LLRLLLRR)


private theorem cover3LLRLLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRLLLL) (hr.symm ▸ cover3LLRLLLR)

public theorem cover3LLRLLL_checked : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover3LLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLL_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.split
                            (Tree.witness (-192 / 149) false)
                            (Tree.witness (-60607241 / 100000000) true))))
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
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
                              (Tree.witness (-60607241 / 100000000) true))))
                        (Tree.witness (-192 / 149) false))
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))))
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRR_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false))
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
            (Tree.witness (15679283 / 100000000) false)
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
            (Tree.witness (-50000000 / 38852541) false)))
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (192 / 41) true))))
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLLTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRLTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false)))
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
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (192 / 41) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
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
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (192 / 41) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))))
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
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 149) false)))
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
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRLRTree : Tree :=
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
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))))))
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
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (25000000 / 5300587) true)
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
            (Tree.witness (192 / 41) true)))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRLTree : Tree :=
  (Tree.split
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
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLLTree : Tree :=
  (Tree.split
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
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLLRTree : Tree :=
  (Tree.split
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
                      (Tree.witness (5 / 32) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 149) false)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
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
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-192 / 149) false)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-50000000 / 38852541) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLRTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRRTree : Tree :=
  (Tree.split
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
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (131 / 256), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))))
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
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLR
private def cover6LRRLLLTree : Tree :=
  (Tree.witness (96 / 71) false)

private theorem cover6LRRLLL : Exterior false false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover6LRRLLLTree (by decide +kernel)

private def cover6LRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 21) false)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 131) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 121) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (4 / 3) false)))
      (Tree.witness (96 / 67) false)))

private theorem cover6LRRLLRLL : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover6LRRLLRLLTree (by decide +kernel)

private def cover6LRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 137) false)
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 83) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 23) false)
                        (Tree.witness (-67 / 192) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (48 / 35) false)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-67 / 192) true)
                                (Tree.split
                                  (Tree.witness (192 / 143) false)
                                  (Tree.witness (-17 / 48) true)))
                              (Tree.witness (192 / 143) false)))
                          (Tree.witness (192 / 139) false))
                        (Tree.witness (-1 / 3) true)))
                    (Tree.split
                      (Tree.witness (96 / 71) false)
                      (Tree.split
                        (Tree.witness (192 / 59) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 143) false)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (64 / 49) false)
                                (Tree.split
                                  (Tree.witness (4 / 3) false)
                                  (Tree.split
                                    (Tree.witness (3 / 64) false)
                                    (Tree.witness (-1 / 3) true))))
                              (Tree.witness (64 / 49) false)))
                          (Tree.witness (96 / 71) false))))))
                (Tree.witness (96 / 71) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1 / 3) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-61 / 192) true)
                            (Tree.witness (3 / 64) false))
                          (Tree.witness (-65 / 192) true))
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.witness (-23 / 64) true))))
          (Tree.split
            (Tree.witness (32 / 27) false)
            (Tree.split
              (Tree.witness (96 / 29) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (1) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 25) false)
                        (Tree.witness (-1 / 3) true))
                      (Tree.split
                        (Tree.witness (96 / 79) false)
                        (Tree.witness (-5 / 16) true)))
                    (Tree.witness (96 / 83) false)))
                (Tree.witness (24 / 19) false))))))
      (Tree.witness (192 / 149) false)))

private theorem cover6LRRLLRLR : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover6LRRLLRLRTree (by decide +kernel)


private theorem cover6LRRLLRL : Exterior false false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6LRRLLRLL) (hr.symm ▸ cover6LRRLLRLR)

private def cover6LRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 9) true)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 47) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (4) true)
                (Tree.witness (-96 / 95) true))
              (Tree.witness (32 / 9) true))
            (Tree.witness (192 / 53) true)))
        (Tree.witness (192 / 139) false)))
    (Tree.split
      (Tree.witness (64 / 19) true)
      (Tree.witness (96 / 83) false)))

private theorem cover6LRRLLRR : Exterior false false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover6LRRLLRRTree (by decide +kernel)


private theorem cover6LRRLLR : Exterior false false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6LRRLLRL) (hr.symm ▸ cover6LRRLLRR)


private theorem cover6LRRLL : Exterior false false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6LRRLLL) (hr.symm ▸ cover6LRRLLR)

private def cover6LRRLRTree : Tree :=
  (Tree.witness (192 / 155) false)

private theorem cover6LRRLR : Exterior false false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 cover6LRRLRTree (by decide +kernel)


private theorem cover6LRRL : Exterior false false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6LRRLL) (hr.symm ▸ cover6LRRLR)

private def cover6LRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 127) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (16 / 11) false))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (96 / 67) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.split
                  (Tree.witness (181 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (175 / 192) false))
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (15 / 16) false)))
          (Tree.witness (48 / 37) false))
        (Tree.witness (-67 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 65) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (181 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (187 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (57 / 64) false))))
          (Tree.witness (192 / 137) false))
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.witness (4 / 3) false)))
      (Tree.split
        (Tree.witness (11 / 12) false)
        (Tree.split
          (Tree.split
            (Tree.witness (63 / 64) false)
            (Tree.witness (-21 / 64) true))
          (Tree.witness (31 / 32) false)))))

private theorem cover6LRRRLL : Exterior false false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover6LRRRLLTree (by decide +kernel)

private def cover6LRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.witness (-3 / 8) true))
              (Tree.witness (32 / 23) false))
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.witness (-23 / 64) true))
                (Tree.split
                  (Tree.witness (96 / 71) false)
                  (Tree.witness (-25 / 64) true))))))
        (Tree.witness (-17 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (16 / 13) false))
            (Tree.witness (-73 / 192) true)))
        (Tree.witness (-37 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-48 / 47) true)
                (Tree.witness (-29 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.witness (-8 / 7) true))
                (Tree.witness (15 / 16) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 145) false)
                  (Tree.witness (-192 / 167) true))
                (Tree.split
                  (Tree.witness (192 / 145) false)
                  (Tree.witness (-71 / 192) true)))
              (Tree.split
                (Tree.witness (-192 / 173) true)
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.witness (-11 / 32) true))))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-71 / 192) true)))
            (Tree.witness (-67 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (173 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.witness (15 / 16) false)
                  (Tree.witness (-17 / 48) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (181 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (85 / 96) false))))
          (Tree.split
            (Tree.witness (173 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 32) false)
                  (Tree.witness (-25 / 64) true))
                (Tree.witness (63 / 64) false))
              (Tree.witness (95 / 96) false))))
        (Tree.witness (-17 / 48) true))))

private theorem cover6LRRRLR : Exterior false false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover6LRRRLRTree (by decide +kernel)


private theorem cover6LRRRL : Exterior false false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6LRRRLL) (hr.symm ▸ cover6LRRRLR)

private def cover6LRRRRLTree : Tree :=
  (Tree.witness (192 / 167) false)

private theorem cover6LRRRRL : Exterior false false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover6LRRRRLTree (by decide +kernel)

private def cover6LRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 151) false)
                  (Tree.split
                    (Tree.witness (-19 / 48) true)
                    (Tree.witness (64 / 55) false)))
                (Tree.witness (16 / 13) false))
              (Tree.witness (96 / 77) false)))
          (Tree.witness (16 / 15) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 79) false)
                  (Tree.witness (-85 / 192) true))
                (Tree.witness (-11 / 24) true))
              (Tree.witness (64 / 51) false))
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (-85 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1) false)
                  (Tree.witness (-64) true))
                (Tree.witness (23 / 24) false))
              (Tree.witness (23 / 24) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-48) true)
                          (Tree.witness (-91 / 192) true))
                        (Tree.witness (191 / 192) false))
                      (Tree.split
                        (Tree.witness (-85 / 192) true)
                        (Tree.witness (-48 / 17) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 5) true)
                          (Tree.witness (91 / 96) false))
                        (Tree.witness (91 / 96) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-96 / 31) false)
                          (Tree.witness (-85 / 192) true))
                        (Tree.witness (-192 / 61) false))))
                  (Tree.split
                    (Tree.witness (-11 / 24) true)
                    (Tree.split
                      (Tree.witness (192) true)
                      (Tree.split
                        (Tree.witness (-31 / 64) true)
                        (Tree.witness (-192 / 65) false)))))
                (Tree.split
                  (Tree.witness (1) false)
                  (Tree.witness (-49 / 96) true)))
              (Tree.split
                (Tree.witness (-64 / 21) false)
                (Tree.witness (61 / 64) false))))))
      (Tree.split
        (Tree.witness (192 / 167) false)
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.witness (63 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 41) false)
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (96 / 79) false))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (192 / 163) false))))
          (Tree.witness (63 / 64) false)))
      (Tree.witness (95 / 96) false)))

private theorem cover6LRRRRR : Exterior false false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover6LRRRRRTree (by decide +kernel)


private theorem cover6LRRRR : Exterior false false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6LRRRRL) (hr.symm ▸ cover6LRRRRR)


private theorem cover6LRRR : Exterior false false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6LRRRL) (hr.symm ▸ cover6LRRRR)


private theorem cover6LRR : Exterior false false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover6LRRL) (hr.symm ▸ cover6LRRR)

public theorem cover6LRR_checked : Exterior false false true (⟨(-1), (0), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover6LRR

end CFM.Six.PhaseCover
