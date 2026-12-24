module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0LLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 192) true)
          (Tree.split
            (Tree.witness (-73 / 192) true)
            (Tree.split
              (Tree.witness (109 / 192) false)
              (Tree.witness (-29 / 64) true))))
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.split
                    (Tree.witness (-5 / 12) true)
                    (Tree.witness (21 / 32) false)))
                (Tree.witness (-25 / 64) true))
              (Tree.witness (-83 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 32) true)
                    (Tree.witness (35 / 64) false))
                  (Tree.split
                    (Tree.witness (-89 / 192) true)
                    (Tree.witness (109 / 192) false)))
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.split
                    (Tree.witness (-95 / 192) true)
                    (Tree.witness (13 / 24) false))))
              (Tree.witness (-31 / 64) true)))))
      (Tree.witness (-27 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 2) true)
                    (Tree.split
                      (Tree.witness (-192 / 17) true)
                      (Tree.split
                        (Tree.witness (-33 / 64) true)
                        (Tree.witness (96 / 25) false))))
                  (Tree.split
                    (Tree.witness (-103 / 192) true)
                    (Tree.witness (-96 / 7) true)))
                (Tree.witness (-31 / 64) true)))
            (Tree.witness (-49 / 96) true)))
        (Tree.witness (-97 / 192) true))
      (Tree.witness (-49 / 96) true)))

private theorem cover0LLLL : Exterior true true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 cover0LLLLTree (by decide +kernel)

private def cover0LLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 31) true)
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.witness (-24 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.witness (-48 / 17) true)))
            (Tree.witness (-19 / 48) true)))
        (Tree.witness (-43 / 96) true))
      (Tree.split
        (Tree.witness (-32 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 19) true)
            (Tree.witness (96 / 67) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.witness (-96 / 29) true)))
            (Tree.witness (-5 / 12) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 9) true)
          (Tree.split
            (Tree.witness (25 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (-192 / 61) true))
              (Tree.witness (97 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.witness (-192 / 53) true))
              (Tree.witness (85 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.split
                  (Tree.witness (-16 / 5) true)
                  (Tree.witness (-101 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (15 / 32) false)
                  (Tree.witness (-101 / 192) true))
                (Tree.witness (-4) true))))
          (Tree.split
            (Tree.witness (29 / 64) false)
            (Tree.split
              (Tree.witness (-97 / 192) true)
              (Tree.witness (43 / 96) false)))))
      (Tree.witness (-4) true)))

private theorem cover0LLLRLLL : Exterior true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover0LLLRLLLTree (by decide +kernel)

private def cover0LLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 109) false)
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.witness (-192 / 61) true)))
          (Tree.witness (16 / 9) false))
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.witness (64 / 37) false)
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (192 / 113) false)))))
      (Tree.witness (-95 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 119) false)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 61) false)
            (Tree.witness (-16 / 5) true))
          (Tree.witness (192 / 119) false)))
      (Tree.witness (192 / 133) false)))

private theorem cover0LLLRLLRL : Exterior true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover0LLLRLLRLTree (by decide +kernel)

private def cover0LLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 7) true)
                (Tree.witness (-95 / 192) true))
              (Tree.witness (-16 / 5) true))
            (Tree.witness (-192 / 47) true))
          (Tree.witness (12 / 7) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.split
                (Tree.witness (-192 / 59) true)
                (Tree.witness (-31 / 64) true)))
            (Tree.split
              (Tree.witness (33 / 64) false)
              (Tree.witness (-192 / 49) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.witness (48 / 29) false))
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 96) false)
                (Tree.witness (-103 / 192) true))
              (Tree.split
                (Tree.witness (192 / 113) false)
                (Tree.witness (96 / 59) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.witness (-24 / 5) true)))
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.witness (-37 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 47) true)
                  (Tree.witness (-13 / 24) true))
                (Tree.witness (-55 / 96) true))))
          (Tree.witness (-107 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 55) true)
        (Tree.split
          (Tree.witness (-64 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 61) false)
              (Tree.witness (-64 / 19) true))
            (Tree.witness (-4) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 25) true)
          (Tree.witness (192 / 127) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.witness (-192 / 49) true))
            (Tree.witness (-192 / 43) true))
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.witness (-19 / 32) true))
              (Tree.witness (-192 / 41) true)))))))

private theorem cover0LLLRLLRR : Exterior true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover0LLLRLLRRTree (by decide +kernel)


private theorem cover0LLLRLLR : Exterior true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0LLLRLLRL) (hr.symm ▸ cover0LLLRLLRR)


private theorem cover0LLLRLL : Exterior true true true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0LLLRLLL) (hr.symm ▸ cover0LLLRLLR)

private def cover0LLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-43 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3) true)
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (-192 / 61) true)))
          (Tree.witness (-71 / 192) true))
        (Tree.witness (-43 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (91 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.witness (-16 / 5) true)
                  (Tree.witness (-33 / 64) true)))
              (Tree.witness (15 / 32) false)))
          (Tree.witness (49 / 96) false))
        (Tree.witness (11 / 24) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 19) true)
          (Tree.split
            (Tree.witness (-192 / 55) true)
            (Tree.split
              (Tree.witness (-192 / 53) true)
              (Tree.witness (-4) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (-64 / 17) true))
              (Tree.witness (13 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.split
                  (Tree.witness (-64 / 19) true)
                  (Tree.witness (-13 / 24) true)))
              (Tree.split
                (Tree.witness (41 / 96) false)
                (Tree.witness (-192 / 47) true))))
          (Tree.split
            (Tree.witness (79 / 192) false)
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (79 / 192) false)))))))

private theorem cover0LLLRLRL : Exterior true true true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover0LLLRLRLTree (by decide +kernel)

private def cover0LLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-97 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.witness (-24 / 7) true)))
          (Tree.split
            (Tree.witness (192 / 125) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 61) false)
                  (Tree.witness (-9 / 16) true))
                (Tree.witness (-13 / 24) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 53) true)
                  (Tree.split
                    (Tree.witness (-16 / 11) false)
                    (Tree.split
                      (Tree.witness (192 / 125) false)
                      (Tree.witness (-64 / 45) false))))
                (Tree.split
                  (Tree.witness (64 / 41) false)
                  (Tree.witness (-101 / 192) true))))))
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.witness (-35 / 64) true))))
      (Tree.witness (-1 / 2) true)))

private theorem cover0LLLRLRRL : Exterior true true true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover0LLLRLRRLTree (by decide +kernel)

private def cover0LLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 96) true)
            (Tree.witness (17 / 32) false))
          (Tree.witness (-7 / 12) true))
        (Tree.witness (-113 / 192) true))
      (Tree.witness (-55 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.split
                  (Tree.witness (-48 / 13) true)
                  (Tree.witness (-109 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 11) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-64 / 45) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.split
                (Tree.witness (-96 / 29) true)
                (Tree.witness (-53 / 96) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-192 / 49) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-49 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-4) true)
                  (Tree.witness (-7 / 12) true))
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-64 / 13) true)))
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 15) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-7 / 12) true))))

private theorem cover0LLLRLRRR : Exterior true true true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover0LLLRLRRRTree (by decide +kernel)


private theorem cover0LLLRLRR : Exterior true true true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0LLLRLRRL) (hr.symm ▸ cover0LLLRLRRR)


private theorem cover0LLLRLR : Exterior true true true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0LLLRLRL) (hr.symm ▸ cover0LLLRLRR)


private theorem cover0LLLRL : Exterior true true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0LLLRLL) (hr.symm ▸ cover0LLLRLR)

private def cover0LLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-101 / 192) true)
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.witness (-192 / 179) false)))
        (Tree.split
          (Tree.witness (-33 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-33 / 64) true)
                    (Tree.split
                      (Tree.witness (-192 / 59) true)
                      (Tree.witness (-103 / 192) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 49) true)
                      (Tree.witness (-35 / 64) true))
                    (Tree.witness (-4) true)))
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 47) true)
                      (Tree.witness (-115 / 192) true))
                    (Tree.witness (-64 / 15) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-33 / 64) true)
                  (Tree.split
                    (Tree.witness (-97 / 192) true)
                    (Tree.split
                      (Tree.witness (3 / 8) false)
                      (Tree.witness (-53 / 96) true))))
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.split
                    (Tree.witness (-109 / 192) true)
                    (Tree.split
                      (Tree.witness (-96 / 23) true)
                      (Tree.witness (-60607241 / 100000000) true))))))
            (Tree.witness (-9 / 16) true))))
      (Tree.split
        (Tree.witness (-101 / 192) true)
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.witness (-64 / 11) true)))
                (Tree.witness (-113 / 192) true))
              (Tree.witness (-7 / 12) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-17 / 32) true))

private theorem cover0LLLRR : Exterior true true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 cover0LLLRRTree (by decide +kernel)


private theorem cover0LLLR : Exterior true true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover0LLLRL) (hr.symm ▸ cover0LLLRR)


private theorem cover0LLL : Exterior true true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover0LLLL) (hr.symm ▸ cover0LLLR)

private def cover0LLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 32) false)
        (Tree.split
          (Tree.witness (-96 / 17) true)
          (Tree.witness (-37 / 96) true)))
      (Tree.witness (97 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (101 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 24) false)
            (Tree.witness (-192 / 25) true))
          (Tree.witness (-3 / 8) true)))
      (Tree.witness (15 / 32) false)))

private theorem cover0LLRLLLL : Exterior true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover0LLRLLLLTree (by decide +kernel)

private def cover0LLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 12) false)
        (Tree.split
          (Tree.witness (-32 / 5) true)
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.witness (-8) true)))))
      (Tree.split
        (Tree.witness (17 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 11) true)
              (Tree.split
                (Tree.witness (-192 / 31) true)
                (Tree.witness (11 / 24) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (53 / 96) false)
                  (Tree.witness (-31 / 64) true))
                (Tree.split
                  (Tree.witness (33 / 64) false)
                  (Tree.witness (-33 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (49 / 96) false)
                  (Tree.witness (-48 / 7) true))
                (Tree.split
                  (Tree.witness (23 / 48) false)
                  (Tree.witness (-96 / 11) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.witness (89 / 192) false))
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.witness (101 / 192) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 13) true)
                (Tree.witness (25 / 48) false))
              (Tree.witness (16 / 7) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 5) true)
                (Tree.witness (13 / 24) false))
              (Tree.witness (-32) true)))
          (Tree.split
            (Tree.witness (13 / 24) false)
            (Tree.split
              (Tree.witness (35 / 64) false)
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.witness (103 / 192) false)))))
        (Tree.witness (-12) true))
      (Tree.split
        (Tree.witness (17 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15 / 32) false)
                  (Tree.witness (-192 / 25) true))
                (Tree.witness (83 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 7) true)
                (Tree.witness (89 / 192) false))
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.witness (64 / 31) false))))
          (Tree.split
            (Tree.witness (43 / 96) false)
            (Tree.split
              (Tree.witness (47 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (91 / 192) false)
                  (Tree.witness (-64 / 5) true))
                (Tree.witness (85 / 192) false))))))))

private theorem cover0LLRLLLR : Exterior true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover0LLRLLLRTree (by decide +kernel)


private theorem cover0LLRLLL : Exterior true true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0LLRLLLL) (hr.symm ▸ cover0LLRLLLR)

private def cover0LLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (13 / 24) false)
      (Tree.witness (91 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (103 / 192) false)
          (Tree.witness (-13 / 32) true))
        (Tree.witness (103 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (103 / 192) false)
          (Tree.witness (-37 / 96) true))
        (Tree.witness (31 / 64) false))))

private theorem cover0LLRLLR : Exterior true true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover0LLRLLRTree (by decide +kernel)


private theorem cover0LLRLL : Exterior true true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0LLRLLL) (hr.symm ▸ cover0LLRLLR)

private def cover0LLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.split
                (Tree.witness (-8) true)
                (Tree.witness (5 / 12) false)))
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.witness (-96 / 11) true)))
          (Tree.witness (-89 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 7) true)
                  (Tree.witness (48 / 13) false))
                (Tree.witness (-35 / 64) true))
              (Tree.split
                (Tree.witness (-12) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16) true)
                    (Tree.split
                      (Tree.witness (83 / 192) false)
                      (Tree.witness (-101 / 192) true)))
                  (Tree.split
                    (Tree.witness (96 / 29) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-16) true)
                          (Tree.witness (-109 / 192) true))
                        (Tree.witness (-24) true))
                      (Tree.witness (-24) true))))))
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (-16) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.split
                (Tree.witness (-16) true)
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 16) true)
                        (Tree.witness (5 / 12) false))
                      (Tree.witness (-53 / 96) true))
                    (Tree.witness (-107 / 192) true)))))
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.split
                (Tree.witness (-12) true)
                (Tree.witness (-107 / 192) true)))))))
    (Tree.split
      (Tree.witness (-12) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 7) true)
                (Tree.witness (71 / 192) false))
              (Tree.witness (77 / 192) false))
            (Tree.witness (-192 / 17) true))
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.witness (5 / 12) false))))
        (Tree.split
          (Tree.witness (-64 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 13) true)
                (Tree.witness (79 / 192) false))
              (Tree.witness (-32) true))
            (Tree.witness (-96 / 5) true))))))

private theorem cover0LLRLRLL : Exterior true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover0LLRLRLLTree (by decide +kernel)

private def cover0LLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 19) true)
      (Tree.split
        (Tree.witness (-23 / 48) true)
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.witness (-53 / 96) true))))
    (Tree.witness (-16) true))

private theorem cover0LLRLRLR : Exterior true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover0LLRLRLRTree (by decide +kernel)


private theorem cover0LLRLRL : Exterior true true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0LLRLRLL) (hr.symm ▸ cover0LLRLRLR)

private def cover0LLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.witness (-192 / 19) true))
              (Tree.witness (-15 / 32) true))
            (Tree.witness (-91 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-16) true)
                  (Tree.witness (-103 / 192) true))
                (Tree.witness (-16) true))
              (Tree.witness (-96 / 5) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 64) true)
                (Tree.witness (64 / 17) false))
              (Tree.witness (-25 / 48) true))))
        (Tree.witness (-47 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 7) true)
            (Tree.witness (-83 / 192) true))
          (Tree.witness (-32) true))
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24) true)
                  (Tree.witness (67 / 192) false))
                (Tree.witness (71 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-16) true)
                  (Tree.witness (-107 / 192) true))
                (Tree.split
                  (Tree.witness (-96 / 5) true)
                  (Tree.witness (-101 / 192) true))))
            (Tree.split
              (Tree.witness (67 / 192) false)
              (Tree.witness (-103 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.split
            (Tree.witness (-64 / 5) true)
            (Tree.witness (-9 / 16) true)))
        (Tree.witness (-101 / 192) true))
      (Tree.split
        (Tree.witness (-16) true)
        (Tree.witness (-47 / 96) true))))

private theorem cover0LLRLRR : Exterior true true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 cover0LLRLRRTree (by decide +kernel)


private theorem cover0LLRLR : Exterior true true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover0LLRLRL) (hr.symm ▸ cover0LLRLRR)


private theorem cover0LLRL : Exterior true true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover0LLRLL) (hr.symm ▸ cover0LLRLR)

private def cover0LLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (91 / 192) false)
        (Tree.split
          (Tree.witness (-96 / 25) true)
          (Tree.witness (-16 / 3) true)))
      (Tree.witness (43 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (95 / 192) false)
                  (Tree.witness (-96 / 25) true))
                (Tree.witness (91 / 192) false))
              (Tree.witness (64 / 35) false))
            (Tree.witness (13 / 24) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 17) true)
                (Tree.witness (7 / 16) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 9) false)
                      (Tree.witness (23 / 48) false))
                    (Tree.witness (-17 / 32) true))
                  (Tree.split
                    (Tree.witness (12 / 7) false)
                    (Tree.split
                      (Tree.witness (-64 / 11) true)
                      (Tree.split
                        (Tree.witness (-192 / 35) true)
                        (Tree.witness (192 / 121) false)))))
                (Tree.split
                  (Tree.witness (11 / 24) false)
                  (Tree.witness (48 / 29) false))))
            (Tree.split
              (Tree.witness (43 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15 / 32) false)
                    (Tree.witness (-9 / 16) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 29) false)
                      (Tree.witness (89 / 192) false))
                    (Tree.witness (-107 / 192) true)))
                (Tree.witness (85 / 192) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 25) true)
              (Tree.witness (32 / 19) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 17) true)
                (Tree.split
                  (Tree.witness (91 / 192) false)
                  (Tree.witness (-96 / 25) true)))
              (Tree.split
                (Tree.witness (-96 / 61) false)
                (Tree.witness (192 / 115) false))))
          (Tree.split
            (Tree.witness (-64 / 11) true)
            (Tree.split
              (Tree.witness (-96 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 31) false)
                    (Tree.split
                      (Tree.witness (-192 / 35) true)
                      (Tree.split
                        (Tree.witness (-16 / 3) true)
                        (Tree.witness (-55 / 96) true))))
                  (Tree.witness (-64 / 13) true))
                (Tree.split
                  (Tree.witness (11 / 24) false)
                  (Tree.witness (-96 / 17) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 33) false)
          (Tree.witness (85 / 192) false))
        (Tree.split
          (Tree.witness (12 / 7) false)
          (Tree.split
            (Tree.witness (64 / 41) false)
            (Tree.witness (29 / 64) false))))))

private theorem cover0LLRRLL : Exterior true true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover0LLRRLLTree (by decide +kernel)

private def cover0LLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.witness (95 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (95 / 192) false)
                  (Tree.witness (-16 / 11) false))
                (Tree.witness (15 / 32) false))
              (Tree.witness (-64 / 39) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 24) false)
                  (Tree.witness (-192 / 125) false))
                (Tree.witness (41 / 96) false))
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.split
                  (Tree.witness (43 / 96) false)
                  (Tree.witness (-96 / 61) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 24) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (29 / 64) false)
                        (Tree.witness (32 / 21) false))
                      (Tree.witness (11 / 24) false))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (-64 / 41) false)
                    (Tree.split
                      (Tree.witness (-96 / 17) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (85 / 192) false)))
            (Tree.split
              (Tree.witness (79 / 192) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (77 / 192) false))))))
      (Tree.split
        (Tree.witness (7 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (27 / 64) false)
              (Tree.witness (48 / 29) false))
            (Tree.witness (85 / 192) false))
          (Tree.witness (19 / 48) false)))))

private theorem cover0LLRRLR : Exterior true true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover0LLRRLRTree (by decide +kernel)


private theorem cover0LLRRL : Exterior true true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0LLRRLL) (hr.symm ▸ cover0LLRRLR)

private def cover0LLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (83 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.split
                (Tree.witness (19 / 48) false)
                (Tree.witness (-37 / 64) true)))
            (Tree.witness (77 / 192) false)))
        (Tree.split
          (Tree.witness (37 / 96) false)
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.witness (71 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-109 / 192) true)
                      (Tree.witness (1 / 96) true))
                    (Tree.split
                      (Tree.witness (-113 / 192) true)
                      (Tree.witness (5 / 12) false)))
                  (Tree.split
                    (Tree.witness (19 / 48) false)
                    (Tree.witness (-37 / 64) true))))
              (Tree.witness (1 / 96) true)))
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.split
                (Tree.witness (37 / 96) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.witness (37 / 96) false))
          (Tree.witness (-113 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 96) false)
                (Tree.split
                  (Tree.witness (-192 / 35) true)
                  (Tree.witness (-53 / 96) true)))
              (Tree.witness (-24 / 5) true))
            (Tree.witness (67 / 192) false)))
        (Tree.witness (23 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 32) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (1 / 64) true))
            (Tree.witness (-1 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 35) true)
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (1 / 64) true)))
        (Tree.split
          (Tree.witness (23 / 64) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (61 / 192) false))))))

private theorem cover0LLRRRLLL : Exterior true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover0LLRRRLLLTree (by decide +kernel)

private def cover0LLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (35 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.witness (1 / 96) true))
            (Tree.witness (37 / 96) false)))
        (Tree.witness (71 / 192) false)))
    (Tree.witness (21 / 64) false))

private theorem cover0LLRRRLLR : Exterior true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover0LLRRRLLRTree (by decide +kernel)


private theorem cover0LLRRRLL : Exterior true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0LLRRRLLL) (hr.symm ▸ cover0LLRRRLLR)

private def cover0LLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 96) true)
            (Tree.witness (-64 / 7) true))
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.witness (-32 / 3) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.witness (71 / 192) false)))
          (Tree.witness (-109 / 192) true)))
      (Tree.witness (-19 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 9) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 5) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-48 / 7) true))
            (Tree.witness (-96 / 11) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.witness (-96 / 13) true))
            (Tree.witness (23 / 64) false))
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 25) true)
                  (Tree.witness (-107 / 192) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-64 / 7) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-96 / 13) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover0LLRRRLRL : Exterior true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover0LLRRRLRLTree (by decide +kernel)

private def cover0LLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.witness (3 / 8) false))
          (Tree.split
            (Tree.witness (-12) true)
            (Tree.split
              (Tree.witness (-96 / 7) true)
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.witness (-12) true)))))
        (Tree.split
          (Tree.witness (71 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.witness (73 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 96) false)
                (Tree.witness (-53 / 96) true))
              (Tree.witness (23 / 64) false)))))
      (Tree.split
        (Tree.witness (-64 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.witness (61 / 192) false)))
          (Tree.witness (-113 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (67 / 192) false)
          (Tree.split
            (Tree.witness (-192 / 19) true)
            (Tree.witness (35 / 96) false)))
        (Tree.witness (23 / 64) false))
      (Tree.split
        (Tree.witness (1 / 48) true)
        (Tree.split
          (Tree.witness (5 / 16) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-192 / 7) true))))))

private theorem cover0LLRRRLRR : Exterior true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover0LLRRRLRRTree (by decide +kernel)


private theorem cover0LLRRRLR : Exterior true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0LLRRRLRL) (hr.symm ▸ cover0LLRRRLRR)


private theorem cover0LLRRRL : Exterior true true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0LLRRRLL) (hr.symm ▸ cover0LLRRRLR)

private def cover0LLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (73 / 192) false)
          (Tree.witness (-19 / 32) true))
        (Tree.witness (65 / 192) false))
      (Tree.witness (1 / 3) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (71 / 192) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (71 / 192) false)))
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (37 / 96) false)
          (Tree.witness (-19 / 32) true))
        (Tree.witness (65 / 192) false))))

private theorem cover0LLRRRR : Exterior true true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 cover0LLRRRRTree (by decide +kernel)


private theorem cover0LLRRR : Exterior true true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover0LLRRRL) (hr.symm ▸ cover0LLRRRR)


private theorem cover0LLRR : Exterior true true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover0LLRRL) (hr.symm ▸ cover0LLRRR)


private theorem cover0LLR : Exterior true true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover0LLRL) (hr.symm ▸ cover0LLRR)


private theorem cover0LL : Exterior true true true (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover0LLL) (hr.symm ▸ cover0LLR)

public theorem cover0LL_checked : Exterior true true true (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := cover0LL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLLTree : Tree :=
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
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (15679283 / 100000000) false)))))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-192 / 149) false))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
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
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-59 / 96) true)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false))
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
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (25000000 / 5300587) true))
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.split
                                (Tree.witness (192 / 41) true)
                                (Tree.witness (-59 / 96) true)))))
                        (Tree.witness (25000000 / 5300587) true)))))
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRLTree : Tree :=
  (Tree.split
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
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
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
          (Tree.witness (-48 / 37) false)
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
                  (Tree.witness (-48 / 37) false)))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLLTree : Tree :=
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
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLLTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLRLTree : Tree :=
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
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLRRTree : Tree :=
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
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 149) false))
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
              (Tree.witness (192 / 41) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (192 / 41) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (192 / 41) true)
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (-59 / 96) true)))))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-59 / 96) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-39 / 64) true))))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-48 / 37) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-17 / 64) true)
                              (Tree.witness (-39 / 64) true))
                            (Tree.witness (-39 / 64) true)))
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLLTree : Tree :=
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
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (-60607241 / 100000000) true))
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
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (192 / 41) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-59 / 96) true)))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-59 / 96) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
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
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-39 / 64) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-17 / 64) true))
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-39 / 64) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-17 / 64) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRRTree : Tree :=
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-192 / 149) false)))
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-48 / 37) false))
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-13 / 48) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (25000000 / 5300587) true))))))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (192 / 41) true)))
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-39 / 64) true)
                            (Tree.witness (-48 / 37) false))
                          (Tree.witness (-50000000 / 38852541) false))))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true)))))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false))))))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-39 / 64) true))))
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
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (-60607241 / 100000000) true))
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRLTree : Tree :=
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
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false))))
          (Tree.witness (-1638027 / 6250000) true))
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
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-17 / 64) true)))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))))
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
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRLRTree : Tree :=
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
            (Tree.witness (-39 / 64) true))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-39 / 64) true))
      (Tree.witness (-13 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false))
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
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
      (Tree.witness (-13 / 48) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRRTree : Tree :=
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-13 / 48) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLL

end CFM.Six.PhaseCover
