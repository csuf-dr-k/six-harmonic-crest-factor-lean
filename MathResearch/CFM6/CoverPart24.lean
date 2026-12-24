module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1LRLRRLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.witness (192 / 95) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 73) true))))
          (Tree.split
            (Tree.witness (64 / 9) true)
            (Tree.split
              (Tree.witness (64 / 9) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (32 / 5) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 31) true))
              (Tree.witness (-19 / 32) true)))
          (Tree.witness (48 / 7) true)))
      (Tree.witness (192 / 103) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (6) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-64 / 25) true)))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (16 / 9) false)))

private theorem cover1LRLRRLLLLLLLL : Exterior true true false (⟨(-1), (-3 / 4), (0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover1LRLRRLLLLLLLLTree (by decide +kernel)

private def cover1LRLRRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 97) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-19 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 101) false)
                  (Tree.witness (32 / 5) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (24 / 13) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (47 / 64) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (192 / 101) false)
        (Tree.split
          (Tree.witness (192 / 101) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (6) true)
                (Tree.witness (48 / 25) false))
              (Tree.witness (64 / 35) false))
            (Tree.split
              (Tree.split
                (Tree.witness (133 / 192) false)
                (Tree.witness (48 / 25) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 13) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (32 / 17) false)))))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (192 / 109) false)
        (Tree.split
          (Tree.witness (12 / 7) false)
          (Tree.split
            (Tree.witness (64 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (64 / 35) false))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (16 / 9) false))))))))

private theorem cover1LRLRRLLLLLLLR : Exterior true true false (⟨(-1), (-3 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover1LRLRRLLLLLLLRTree (by decide +kernel)


private theorem cover1LRLRRLLLLLLL : Exterior true true false (⟨(-1), (-3 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-3 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1LRLRRLLLLLLLL) (hr.symm ▸ cover1LRLRRLLLLLLLR)

private def cover1LRLRRLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 31) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.witness (6) true)
              (Tree.witness (-64 / 25) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.witness (-64 / 25) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.witness (-11 / 16) true)))
          (Tree.witness (192 / 31) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover1LRLRRLLLLLLRL : Exterior true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover1LRLRRLLLLLLRLTree (by decide +kernel)

private def cover1LRLRRLLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (139 / 192) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 5) true)))
          (Tree.witness (71 / 96) false))
        (Tree.witness (139 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 7) true)
          (Tree.witness (139 / 192) false))
        (Tree.witness (137 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 17) true)
          (Tree.split
            (Tree.witness (43 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 35) false)
                (Tree.split
                  (Tree.witness (24 / 13) false)
                  (Tree.witness (133 / 192) false)))
              (Tree.witness (192 / 103) false))))
        (Tree.witness (16 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.witness (6) true)
          (Tree.split
            (Tree.witness (127 / 192) false)
            (Tree.witness (192 / 37) true)))
        (Tree.witness (64 / 11) true))))

private theorem cover1LRLRRLLLLLLRRL : Exterior true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover1LRLRRLLLLLLRRLTree (by decide +kernel)

private def cover1LRLRRLLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (64 / 11) true))
                (Tree.witness (-2 / 3) true)))
            (Tree.witness (-45 / 64) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (53 / 64) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (19 / 24) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 37) false)
          (Tree.split
            (Tree.witness (192 / 113) false)
            (Tree.witness (-192 / 67) true)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (139 / 192) false))
                  (Tree.witness (17 / 24) false))
                (Tree.witness (145 / 192) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 71) true)
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (73 / 96) false)))
              (Tree.witness (192 / 113) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (96 / 55) false))
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.witness (192 / 113) false))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover1LRLRRLLLLLLRRR : Exterior true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 cover1LRLRRLLLLLLRRRTree (by decide +kernel)


private theorem cover1LRLRRLLLLLLRR : Exterior true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover1LRLRRLLLLLLRRL) (hr.symm ▸ cover1LRLRRLLLLLLRRR)


private theorem cover1LRLRRLLLLLLR : Exterior true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover1LRLRRLLLLLLRL) (hr.symm ▸ cover1LRLRRLLLLLLRR)


private theorem cover1LRLRRLLLLLL : Exterior true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1LRLRRLLLLLLL) (hr.symm ▸ cover1LRLRRLLLLLLR)

private def cover1LRLRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (64 / 9) true))
            (Tree.witness (-113 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (96 / 17) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (32 / 19) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 16) true)
                    (Tree.witness (48 / 25) false))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (32 / 17) false)))
                (Tree.witness (-53 / 96) true))
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.witness (43 / 64) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (64 / 35) false)
                      (Tree.witness (-60607241 / 100000000) true))))))
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.witness (-113 / 192) true)))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (64 / 35) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (64 / 37) false)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (64 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.witness (71 / 96) false)
          (Tree.witness (96 / 17) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.witness (-133 / 192) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (96 / 19) true))))))

private theorem cover1LRLRRLLLLLR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover1LRLRRLLLLLRTree (by decide +kernel)


private theorem cover1LRLRRLLLLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1LRLRRLLLLLL) (hr.symm ▸ cover1LRLRRLLLLLR)

private def cover1LRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 35) false)
      (Tree.split
        (Tree.witness (16 / 9) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.split
                (Tree.witness (64 / 35) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (59 / 96) false)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (192 / 109) false))
          (Tree.witness (192 / 113) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 55) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-101 / 192) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-13 / 24) true))))
            (Tree.witness (192 / 113) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 109) false)
              (Tree.split
                (Tree.witness (192 / 113) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (96 / 55) false))
                    (Tree.witness (64 / 39) false)))))
            (Tree.witness (64 / 37) false))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (5 / 8) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (59 / 96) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 109) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (19 / 32) false)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (29 / 48) false)
                    (Tree.witness (32 / 19) false)))
                (Tree.witness (32 / 7) true))))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (96 / 59) false))))))

private theorem cover1LRLRRLLLLR : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover1LRLRRLLLLRTree (by decide +kernel)


private theorem cover1LRLRRLLLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1LRLRRLLLLL) (hr.symm ▸ cover1LRLRRLLLLR)

private def cover1LRLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (32 / 19) false))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-48 / 17) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-64 / 23) true))
        (Tree.witness (-192 / 145) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 17) false)
                (Tree.witness (-23 / 32) true))
              (Tree.split
                (Tree.witness (48 / 35) false)
                (Tree.witness (-17 / 24) true))))
          (Tree.witness (96 / 61) false))
        (Tree.witness (48 / 35) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 48) true)
          (Tree.split
            (Tree.witness (-64 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-143 / 192) true)
                    (Tree.witness (48 / 29) false))
                  (Tree.witness (-47 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (192 / 131) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 4) true)
                    (Tree.witness (64 / 41) false))
                  (Tree.split
                    (Tree.witness (-149 / 192) true)
                    (Tree.witness (-192 / 65) true)))))))
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.witness (-64 / 23) true)
            (Tree.split
              (Tree.witness (-192 / 67) true)
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (-49 / 64) true))))))))

private theorem cover1LRLRRLLLRLL : Exterior true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover1LRLRRLLLRLLTree (by decide +kernel)

private def cover1LRLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (8 / 5) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-2 / 3) true)))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (16 / 11) false)
            (Tree.witness (-48 / 35) false))))
      (Tree.witness (-64 / 49) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-3 / 4) true)
          (Tree.split
            (Tree.witness (16 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-47 / 64) true))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-73 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-17 / 24) true))
                (Tree.witness (-47 / 64) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-35 / 48) true)))
            (Tree.witness (-137 / 192) true)))
        (Tree.split
          (Tree.witness (-151 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.witness (96 / 73) false)
                (Tree.witness (-151 / 192) true)))
            (Tree.witness (-37 / 48) true))))))

private theorem cover1LRLRRLLLRLR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover1LRLRRLLLRLRTree (by decide +kernel)


private theorem cover1LRLRRLLLRL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1LRLRRLLLRLL) (hr.symm ▸ cover1LRLRRLLLRLR)

private def cover1LRLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 61) false)
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 59) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 115) false)
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (64 / 41) false)))
            (Tree.witness (32 / 19) false))
          (Tree.split
            (Tree.witness (-24 / 17) false)
            (Tree.witness (96 / 59) false))))
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 41) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (64 / 43) false)))
                (Tree.witness (32 / 7) true)))
            (Tree.witness (8 / 5) false))
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 2) false)
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.witness (64 / 47) false)))))
            (Tree.witness (64 / 41) false))))))

private theorem cover1LRLRRLLLRR : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover1LRLRRLLLRRTree (by decide +kernel)


private theorem cover1LRLRRLLLR : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1LRLRRLLLRL) (hr.symm ▸ cover1LRLRRLLLRR)


private theorem cover1LRLRRLLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LRLRRLLLL) (hr.symm ▸ cover1LRLRRLLLR)

private def cover1LRLRRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (32 / 17) false)
          (Tree.split
            (Tree.witness (192 / 103) false)
            (Tree.split
              (Tree.split
                (Tree.witness (21 / 32) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 103) false)))
              (Tree.witness (65 / 96) false)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (192 / 113) false)
              (Tree.witness (-131 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (96 / 49) false)
          (Tree.witness (65 / 96) false)))
      (Tree.witness (-45 / 64) true)))

private theorem cover1LRLRRLLRLLLL : Exterior true true false (⟨(-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover1LRLRRLLRLLLLTree (by decide +kernel)

private def cover1LRLRRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (23 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (125 / 192) false)
                (Tree.split
                  (Tree.witness (11 / 16) false)
                  (Tree.witness (192 / 103) false)))
              (Tree.witness (127 / 192) false))
            (Tree.witness (21 / 32) false))
          (Tree.witness (43 / 64) false)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.witness (96 / 53) false))
                (Tree.split
                  (Tree.witness (-71 / 96) true)
                  (Tree.witness (192 / 109) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (96 / 53) false))
                (Tree.witness (-71 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (133 / 192) false)
                  (Tree.split
                    (Tree.witness (96 / 55) false)
                    (Tree.witness (67 / 96) false)))
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (192 / 119) false)))
              (Tree.split
                (Tree.witness (2 / 3) false)
                (Tree.witness (-71 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (192 / 109) false)
                    (Tree.witness (-43 / 64) true)))
                (Tree.witness (-23 / 32) true))
              (Tree.witness (-23 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (65 / 96) false)
                (Tree.split
                  (Tree.witness (-3 / 4) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.witness (35 / 48) false))
                    (Tree.witness (-23 / 32) true))))
              (Tree.witness (-67 / 96) true))))))
    (Tree.split
      (Tree.witness (65 / 96) false)
      (Tree.witness (-71 / 96) true)))

private theorem cover1LRLRRLLRLLLR : Exterior true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover1LRLRRLLRLLLRTree (by decide +kernel)


private theorem cover1LRLRRLLRLLL : Exterior true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover1LRLRRLLRLLLL) (hr.symm ▸ cover1LRLRRLLRLLLR)

private def cover1LRLRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 48) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (133 / 192) false)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (127 / 192) false)
                  (Tree.witness (-71 / 96) true))
                (Tree.witness (-71 / 96) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (21 / 32) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover1LRLRRLLRLLR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover1LRLRRLLRLLRTree (by decide +kernel)


private theorem cover1LRLRRLLRLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover1LRLRRLLRLLL) (hr.symm ▸ cover1LRLRRLLRLLR)

private def cover1LRLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 109) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 17) false)
              (Tree.witness (31 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 9) false)
                (Tree.witness (119 / 192) false))
              (Tree.witness (119 / 192) false)))
          (Tree.split
            (Tree.witness (96 / 53) false)
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.split
                (Tree.witness (64 / 37) false)
                (Tree.witness (7 / 12) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 37) false)
            (Tree.split
              (Tree.witness (64 / 37) false)
              (Tree.split
                (Tree.witness (48 / 29) false)
                (Tree.split
                  (Tree.witness (121 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 19) false)
                      (Tree.witness (-139 / 192) true))
                    (Tree.witness (12 / 7) false))))))
          (Tree.witness (64 / 37) false)))
      (Tree.split
        (Tree.witness (29 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 37) false)
            (Tree.split
              (Tree.witness (96 / 55) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (115 / 192) false)
                  (Tree.split
                    (Tree.witness (-37 / 48) true)
                    (Tree.witness (12 / 7) false)))
                (Tree.witness (39 / 64) false))))
          (Tree.witness (64 / 37) false)))))

private theorem cover1LRLRRLLRLRL : Exterior true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover1LRLRRLLRLRLTree (by decide +kernel)

private def cover1LRLRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (59 / 96) false)
                (Tree.witness (96 / 53) false))
              (Tree.witness (5 / 8) false)))
          (Tree.witness (-9 / 16) true))
        (Tree.split
          (Tree.witness (96 / 53) false)
          (Tree.witness (-107 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (12 / 7) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (192 / 113) false)))
    (Tree.split
      (Tree.witness (115 / 192) false)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 113) false))))

private theorem cover1LRLRRLLRLRRL : Exterior true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover1LRLRRLLRLRRLTree (by decide +kernel)

private def cover1LRLRRLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (61 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (113 / 192) false)
              (Tree.witness (16 / 9) false))
            (Tree.witness (7 / 12) false))
          (Tree.witness (19 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 96) false)
              (Tree.split
                (Tree.witness (29 / 48) false)
                (Tree.witness (48 / 29) false)))
            (Tree.witness (109 / 192) false))
          (Tree.witness (37 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 55) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (96 / 55) false))
              (Tree.witness (64 / 39) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (64 / 37) false))
              (Tree.witness (-11 / 16) true)))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (59 / 96) false)
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.split
                  (Tree.witness (48 / 29) false)
                  (Tree.witness (-11 / 16) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (32 / 19) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-65 / 96) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (41 / 64) false))))
      (Tree.split
        (Tree.witness (192 / 115) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 115) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (12 / 7) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (32 / 19) false))
              (Tree.witness (96 / 59) false)))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (37 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (8 / 5) false)
                  (Tree.witness (-17 / 24) true))
                (Tree.witness (192 / 121) false))))))))

private theorem cover1LRLRRLLRLRRRL : Exterior true true false (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 cover1LRLRRLLRLRRRLTree (by decide +kernel)

private def cover1LRLRRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (37 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.witness (119 / 192) false))
        (Tree.witness (-47 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 37) false)
          (Tree.split
            (Tree.witness (48 / 29) false)
            (Tree.witness (109 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-133 / 192) true))
          (Tree.witness (37 / 64) false)))))

private theorem cover1LRLRRLLRLRRRR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 cover1LRLRRLLRLRRRRTree (by decide +kernel)


private theorem cover1LRLRRLLRLRRR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover1LRLRRLLRLRRRL) (hr.symm ▸ cover1LRLRRLLRLRRRR)


private theorem cover1LRLRRLLRLRR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover1LRLRRLLRLRRL) (hr.symm ▸ cover1LRLRRLLRLRRR)


private theorem cover1LRLRRLLRLR : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover1LRLRRLLRLRL) (hr.symm ▸ cover1LRLRRLLRLRR)


private theorem cover1LRLRRLLRL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1LRLRRLLRLL) (hr.symm ▸ cover1LRLRRLLRLR)

private def cover1LRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 96) true)
        (Tree.witness (-23 / 32) true))
      (Tree.witness (-47 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 59) true)
          (Tree.split
            (Tree.witness (192 / 113) false)
            (Tree.witness (-32 / 23) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 59) false)
                (Tree.split
                  (Tree.witness (192 / 119) false)
                  (Tree.split
                    (Tree.witness (192 / 121) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-73 / 96) true)
                        (Tree.witness (192 / 115) false))
                      (Tree.witness (-3 / 4) true)))))
              (Tree.witness (192 / 115) false))
            (Tree.witness (-64 / 19) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.witness (48 / 29) false))
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.witness (96 / 61) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.witness (192 / 119) false))
            (Tree.witness (-32 / 23) false))
          (Tree.witness (-192 / 137) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 31) false)
                    (Tree.witness (-143 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-35 / 48) true)
                        (Tree.witness (192 / 119) false))
                      (Tree.split
                        (Tree.witness (-37 / 48) true)
                        (Tree.witness (192 / 121) false)))
                    (Tree.witness (-71 / 96) true)))
                (Tree.witness (-17 / 24) true))
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.split
                  (Tree.witness (64 / 41) false)
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-47 / 64) true)
                        (Tree.witness (96 / 61) false))
                      (Tree.split
                        (Tree.witness (-25 / 32) true)
                        (Tree.witness (64 / 41) false)))))))
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.split
                  (Tree.witness (-64 / 43) false)
                  (Tree.split
                    (Tree.witness (3 / 2) false)
                    (Tree.witness (-149 / 192) true))))))
          (Tree.split
            (Tree.split
              (Tree.witness (-151 / 192) true)
              (Tree.split
                (Tree.witness (64 / 41) false)
                (Tree.witness (-145 / 192) true)))
            (Tree.witness (-151 / 192) true))))))

private theorem cover1LRLRRLLRR : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover1LRLRRLLRRTree (by decide +kernel)


private theorem cover1LRLRRLLR : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LRLRRLLRL) (hr.symm ▸ cover1LRLRRLLRR)


private theorem cover1LRLRRLL : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LRLRRLLL) (hr.symm ▸ cover1LRLRRLLR)

public theorem cover1LRLRRLL_checked : Exterior true true false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover1LRLRRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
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
              (Tree.witness (-50000000 / 18699419) true)))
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))))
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
                    (Tree.witness (-1638027 / 6250000) true))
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
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-60607241 / 100000000) true)))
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
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLLRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLRTree : Tree :=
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
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-39 / 64) true))))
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
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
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
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-17 / 64) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRRRTree : Tree :=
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
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-17 / 64) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-17 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (149 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-99 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-99 / 256), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLLRR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLLTree : Tree :=
  (Tree.witness (-53 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-121 / 192) true)))
                  (Tree.witness (9 / 64) false))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (9 / 64) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-5 / 8) true)))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-121 / 192) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-9 / 32) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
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
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-55 / 192) true)))
          (Tree.witness (-5 / 8) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-61 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.witness (7 / 48) false))
                    (Tree.witness (-61 / 96) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-61 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (7 / 48) false))))
                (Tree.witness (9 / 64) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-9 / 32) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-9 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (9 / 64) false))))
            (Tree.witness (13 / 96) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-55 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (9 / 64) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (9 / 64) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-41 / 64) true)
                                  (Tree.witness (-1638027 / 6250000) true))
                                (Tree.witness (-13 / 48) true)))
                            (Tree.split
                              (Tree.witness (7 / 48) false)
                              (Tree.witness (-61 / 96) true)))
                          (Tree.witness (9 / 64) false))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.witness (9 / 64) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-55 / 192) true))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-9 / 32) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-55 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (9 / 64) false)))
          (Tree.witness (32 / 7) true))
        (Tree.witness (13 / 96) false))
      (Tree.witness (-55 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (32 / 7) true))))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-9 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-53 / 192) true))
                        (Tree.witness (9 / 64) false)))
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (9 / 64) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (9 / 64) false)))
              (Tree.witness (9 / 64) false)))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (7 / 48) false)))))
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (192 / 43) true)))
          (Tree.split
            (Tree.witness (-5 / 8) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-61 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (192 / 43) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (7 / 48) false))
              (Tree.witness (-5 / 8) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (7 / 48) false))
              (Tree.witness (-41 / 64) true)))
          (Tree.witness (-121 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-13 / 48) true))))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-121 / 192) true)))
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-53 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-9 / 32) true)))
              (Tree.witness (-61 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.witness (192 / 43) true)))
    (Tree.witness (-61 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true)))
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-61 / 96) true)))
            (Tree.witness (9 / 64) false))))
      (Tree.witness (-61 / 96) true))
    (Tree.witness (-61 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-55 / 192) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true)))
            (Tree.witness (-55 / 192) true)))))
    (Tree.split
      (Tree.witness (-9 / 32) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.witness (-55 / 192) true))
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.witness (-55 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (9 / 64) false))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (32 / 7) true))
            (Tree.witness (-121 / 192) true))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (32 / 7) true))))
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.witness (9 / 64) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-19 / 64) true))))
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-19 / 64) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-5 / 8) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.witness (32 / 7) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.witness (192 / 41) true))
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.witness (192 / 43) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (32 / 7) true))
              (Tree.witness (9 / 64) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-53 / 192) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (9 / 64) false))))))
      (Tree.witness (7 / 48) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-5 / 8) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true))))
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (9 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.witness (-53 / 192) true)))))
          (Tree.witness (9 / 64) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-53 / 192) true))))
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (32 / 7) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (9 / 64) false)))
            (Tree.witness (192 / 43) true))
          (Tree.witness (9 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-61 / 96) true))
                    (Tree.witness (-61 / 96) true))))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-41 / 64) true)))
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 64) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-61 / 96) true)))
                (Tree.witness (7 / 48) false))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-61 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLLR : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-5 / 32), (-19 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (9 / 64) false)
      (Tree.split
        (Tree.witness (-121 / 192) true)
        (Tree.witness (13 / 96) false)))
    (Tree.split
      (Tree.witness (9 / 64) false)
      (Tree.witness (-31 / 48) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.witness (-53 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-55 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.witness (-9 / 32) true)))))
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-121 / 192) true))))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-9 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (32 / 7) true))
              (Tree.witness (7 / 48) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-55 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-9 / 32) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (7 / 48) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-53 / 192) true)
                            (Tree.witness (-61 / 96) true))
                          (Tree.witness (-61 / 96) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-41 / 64) true)
                        (Tree.witness (-53 / 192) true))
                      (Tree.witness (9 / 64) false)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (9 / 64) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (9 / 64) false))))
                (Tree.witness (13 / 96) false))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (-9 / 32) true))
            (Tree.witness (9 / 64) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 43) true)
    (Tree.split
      (Tree.witness (13 / 96) false)
      (Tree.witness (192 / 43) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-31 / 48) true))
        (Tree.witness (-31 / 48) true))
      (Tree.witness (-31 / 48) true))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (192 / 43) true))))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.witness (-41 / 64) true))
        (Tree.witness (-41 / 64) true))
      (Tree.witness (-41 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (-41 / 64) true)
                        (Tree.witness (192 / 43) true))))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-41 / 64) true)))
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-61 / 96) true)
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (9 / 64) false)))
                      (Tree.witness (9 / 64) false)))
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.witness (9 / 64) false))))
                (Tree.witness (9 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (192 / 43) true))))))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (192 / 43) true))
            (Tree.witness (13 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-61 / 96) true))))
            (Tree.witness (9 / 64) false)))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.witness (192 / 43) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (43 / 64), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (13 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (9 / 64) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (13 / 96) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-53 / 192) true))
                  (Tree.witness (9 / 64) false))))
            (Tree.witness (13 / 96) false)))
        (Tree.witness (13 / 96) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (192 / 43) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (13 / 96) false))
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-31 / 48) true)))
        (Tree.witness (13 / 96) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.witness (-19 / 64) true))
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.witness (-19 / 64) true))))
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-19 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (25 / 192) false)))))
            (Tree.witness (-19 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLRR

end CFM.Six.PhaseCover
