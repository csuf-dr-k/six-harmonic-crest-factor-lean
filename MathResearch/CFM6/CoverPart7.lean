module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0LRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 113) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (97 / 192) false)
                (Tree.witness (192 / 113) false))
              (Tree.witness (95 / 192) false))
            (Tree.witness (103 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 19) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-53 / 96) true)
                      (Tree.witness (15679283 / 100000000) true))))
                (Tree.witness (192 / 119) false))
              (Tree.witness (192 / 121) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.witness (48 / 31) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.witness (192 / 119) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 48) false)
                  (Tree.witness (-107 / 192) true))
                (Tree.split
                  (Tree.witness (96 / 59) false)
                  (Tree.split
                    (Tree.witness (48 / 31) false)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (29 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 48) false)
                  (Tree.witness (15679283 / 100000000) true))
                (Tree.witness (64 / 45) false))
              (Tree.witness (29 / 64) false)))))
      (Tree.witness (64 / 43) false))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 35) false)
        (Tree.split
          (Tree.witness (192 / 115) false)
          (Tree.witness (85 / 192) false)))
      (Tree.witness (96 / 61) false)))

private theorem cover0LRRRLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover0LRRRLLLTree (by decide +kernel)

private def cover0LRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 24) false)
        (Tree.witness (13 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 64) false)
                  (Tree.witness (15679283 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 43) false)
                    (Tree.split
                      (Tree.witness (96 / 65) false)
                      (Tree.witness (53 / 96) false)))
                  (Tree.witness (192 / 127) false)))
              (Tree.split
                (Tree.witness (49 / 96) false)
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (96 / 61) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (107 / 192) false)
                  (Tree.split
                    (Tree.witness (192 / 121) false)
                    (Tree.witness (25 / 48) false)))
                (Tree.split
                  (Tree.witness (-41 / 48) true)
                  (Tree.witness (192 / 133) false)))
              (Tree.split
                (Tree.witness (33 / 64) false)
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.witness (192 / 125) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 48) false)
                (Tree.split
                  (Tree.witness (53 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 43) false)
                      (Tree.witness (25 / 48) false))
                    (Tree.witness (101 / 192) false))))
              (Tree.witness (33 / 64) false))))
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.witness (24 / 17) false))
              (Tree.split
                (Tree.witness (19 / 192) true)
                (Tree.witness (64 / 45) false)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 109) false)
          (Tree.witness (15 / 32) false))
        (Tree.witness (29 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 115) false)
          (Tree.split
            (Tree.witness (64 / 39) false)
            (Tree.split
              (Tree.witness (49 / 96) false)
              (Tree.witness (192 / 115) false))))
        (Tree.witness (96 / 65) false))))

private theorem cover0LRRRLLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover0LRRRLLRTree (by decide +kernel)


private theorem cover0LRRRLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0LRRRLLL) (hr.symm ▸ cover0LRRRLLR)

private def cover0LRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (33 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (7 / 16) false))
            (Tree.split
              (Tree.split
                (Tree.witness (89 / 192) false)
                (Tree.split
                  (Tree.witness (89 / 192) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (7 / 16) false)))
          (Tree.witness (29 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.witness (-35 / 48) true))
              (Tree.witness (-192 / 109) false))
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.split
                (Tree.witness (95 / 192) false)
                (Tree.witness (-83 / 96) true))))
          (Tree.witness (-37 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 21) false)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-43 / 64) true)))
              (Tree.split
                (Tree.witness (7 / 16) false)
                (Tree.split
                  (Tree.witness (-64 / 37) false)
                  (Tree.split
                    (Tree.witness (64 / 43) false)
                    (Tree.witness (5 / 12) false)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 21) false)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-21 / 32) true))
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-137 / 192) true)))
              (Tree.split
                (Tree.witness (85 / 192) false)
                (Tree.witness (64 / 45) false))))
          (Tree.witness (-11 / 16) true))))
    (Tree.split
      (Tree.witness (11 / 24) false)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 61) false)
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 48) false)
              (Tree.witness (32 / 19) false))
            (Tree.witness (-169 / 192) true)))
        (Tree.witness (43 / 96) false))))

private theorem cover0LRRRLRL : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover0LRRRLRLTree (by decide +kernel)

private def cover0LRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (47 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 48) false)
                (Tree.witness (-77 / 96) true))
              (Tree.witness (33 / 64) false))
            (Tree.witness (25 / 48) false))
          (Tree.witness (-51 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 64) false)
                  (Tree.split
                    (Tree.witness (48 / 35) false)
                    (Tree.split
                      (Tree.witness (-137 / 192) true)
                      (Tree.witness (85 / 192) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 67) false)
                    (Tree.witness (-71 / 96) true))
                  (Tree.witness (192 / 143) false)))
              (Tree.split
                (Tree.witness (7 / 16) false)
                (Tree.split
                  (Tree.witness (89 / 192) false)
                  (Tree.witness (7 / 16) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (89 / 192) false)
                (Tree.split
                  (Tree.witness (97 / 192) false)
                  (Tree.split
                    (Tree.witness (64 / 47) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (29 / 64) false)
                          (Tree.witness (192 / 145) false))
                        (Tree.witness (41 / 96) false))
                      (Tree.witness (11 / 24) false)))))
              (Tree.witness (85 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.witness (83 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (85 / 192) false)
                (Tree.split
                  (Tree.witness (-73 / 96) true)
                  (Tree.witness (-35 / 48) true)))
              (Tree.witness (27 / 64) false))))))
    (Tree.split
      (Tree.witness (43 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (97 / 192) false)
              (Tree.witness (96 / 59) false))
            (Tree.witness (15 / 32) false))
          (Tree.witness (-23 / 24) true))
        (Tree.witness (41 / 96) false))))

private theorem cover0LRRRLRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover0LRRRLRRTree (by decide +kernel)


private theorem cover0LRRRLR : Exterior true true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0LRRRLRL) (hr.symm ▸ cover0LRRRLRR)


private theorem cover0LRRRL : Exterior true true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0LRRRLL) (hr.symm ▸ cover0LRRRLR)

private def cover0LRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 64) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (3 / 32) true)))
          (Tree.witness (7 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.witness (-37 / 64) true)))
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (1 / 12) true)))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 145) false)
            (Tree.witness (192 / 143) false))
          (Tree.witness (48 / 35) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 23) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.witness (24 / 19) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover0LRRRRLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover0LRRRRLLLTree (by decide +kernel)

private def cover0LRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 121) false)
                (Tree.split
                  (Tree.witness (-192 / 13) true)
                  (Tree.witness (19 / 192) true)))
              (Tree.witness (-96 / 7) true))
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.witness (11 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 9) false)
              (Tree.witness (-16) true))
            (Tree.witness (48 / 29) false)))
        (Tree.split
          (Tree.witness (1 / 12) true)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 192) true)
              (Tree.witness (7 / 96) true))
            (Tree.witness (13 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 16) false)
              (Tree.witness (-7 / 12) true))
            (Tree.split
              (Tree.witness (19 / 48) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (79 / 192) false)
              (Tree.witness (-32) true))
            (Tree.split
              (Tree.witness (73 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (71 / 192) false)
                  (Tree.witness (13 / 192) true))
                (Tree.witness (-115 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (85 / 192) false)
              (Tree.split
                (Tree.witness (7 / 96) true)
                (Tree.witness (-9 / 16) true)))
            (Tree.witness (1 / 12) true))
          (Tree.split
            (Tree.split
              (Tree.witness (27 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 5) true)
                  (Tree.witness (1 / 16) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-109 / 192) true)
                    (Tree.witness (192) true))
                  (Tree.split
                    (Tree.witness (13 / 192) true)
                    (Tree.split
                      (Tree.witness (-96) true)
                      (Tree.witness (11 / 192) true))))))
            (Tree.split
              (Tree.witness (37 / 96) false)
              (Tree.witness (11 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-24) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.witness (5 / 192) true))
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.witness (1 / 64) true))))
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.split
              (Tree.witness (7 / 192) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover0LRRRRLLRL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover0LRRRRLLRLTree (by decide +kernel)

private def cover0LRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 131) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 64) false)
              (Tree.split
                (Tree.witness (3 / 64) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (96 / 71) false))
          (Tree.witness (71 / 192) false))
        (Tree.witness (96 / 71) false)))
    (Tree.split
      (Tree.witness (1 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (1 / 192) true)))
        (Tree.witness (1 / 48) true))))

private theorem cover0LRRRRLLRR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover0LRRRRLLRRTree (by decide +kernel)


private theorem cover0LRRRRLLR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover0LRRRRLLRL) (hr.symm ▸ cover0LRRRRLLRR)


private theorem cover0LRRRRLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0LRRRRLLL) (hr.symm ▸ cover0LRRRRLLR)

private def cover0LRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (11 / 192) true))
            (Tree.witness (11 / 192) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (1 / 24) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 96) true)
          (Tree.split
            (Tree.witness (192 / 157) false)
            (Tree.witness (1 / 16) true)))
        (Tree.split
          (Tree.witness (7 / 192) true)
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.witness (5 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 64) true)
        (Tree.split
          (Tree.witness (1 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 24) true)
                  (Tree.split
                    (Tree.witness (1 / 24) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (1 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 64) true)
                  (Tree.witness (192) true))
                (Tree.witness (1 / 96) true)))
            (Tree.witness (1 / 48) true))))
      (Tree.witness (1 / 24) true)))

private theorem cover0LRRRRLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover0LRRRRLRTree (by decide +kernel)


private theorem cover0LRRRRL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0LRRRRLL) (hr.symm ▸ cover0LRRRRLR)

private def cover0LRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-37 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 71) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.witness (19 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 32) false)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (25 / 64) false))
              (Tree.witness (5 / 12) false)))
          (Tree.witness (19 / 48) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (71 / 192) false)
                (Tree.split
                  (Tree.witness (3 / 8) false)
                  (Tree.witness (-131 / 192) true)))
              (Tree.witness (17 / 48) false)))
          (Tree.witness (17 / 48) false))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover0LRRRRRL : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover0LRRRRRLTree (by decide +kernel)

private def cover0LRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (1 / 12) true)))
          (Tree.witness (3 / 32) true))
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (27 / 64) false))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 157) false))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 12) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (48 / 37) false)
                (Tree.witness (-23 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 12) true)
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (13 / 192) true))))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (13 / 192) true)))
        (Tree.split
          (Tree.witness (-139 / 192) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (3 / 8) false)
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover0LRRRRRRL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover0LRRRRRRLTree (by decide +kernel)

private def cover0LRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (85 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (1 / 24) true))
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 96) true)
                (Tree.split
                  (Tree.witness (1 / 48) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (1 / 32) true))))
              (Tree.witness (1 / 96) true))))
        (Tree.witness (-7 / 12) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (71 / 192) false)
              (Tree.witness (64 / 53) false))
            (Tree.witness (23 / 64) false))
          (Tree.witness (3 / 64) true))
        (Tree.witness (17 / 48) false))
      (Tree.split
        (Tree.witness (1 / 48) true)
        (Tree.witness (-17 / 24) true))))

private theorem cover0LRRRRRRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover0LRRRRRRRTree (by decide +kernel)


private theorem cover0LRRRRRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0LRRRRRRL) (hr.symm ▸ cover0LRRRRRRR)


private theorem cover0LRRRRR : Exterior true true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0LRRRRRL) (hr.symm ▸ cover0LRRRRRR)


private theorem cover0LRRRR : Exterior true true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover0LRRRRL) (hr.symm ▸ cover0LRRRRR)


private theorem cover0LRRR : Exterior true true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover0LRRRL) (hr.symm ▸ cover0LRRRR)

public theorem cover0LRRR_checked : Exterior true true true (⟨(-1), (0), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover0LRRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRLTree : Tree :=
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
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRL : Exterior false true false (⟨(-3 / 16), (-95 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-95 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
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
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 18699419) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRRL : Exterior false true false (⟨(-95 / 512), (-47 / 256), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-95 / 512), (-47 / 256), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRRR : Exterior false true false (⟨(-95 / 512), (-47 / 256), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-95 / 512), (-47 / 256), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRR : Exterior false true false (⟨(-95 / 512), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-95 / 512), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-95 / 512), (-47 / 256), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-95 / 512), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-95 / 512), (-47 / 256), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-95 / 512), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-95 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-95 / 512), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRRTree : Tree :=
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
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (147 / 256), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (147 / 256), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (147 / 256), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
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
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-47 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-25 / 96) true)))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  Tree.localLeaf)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  Tree.localLeaf))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  Tree.localLeaf)
                (Tree.witness (15679283 / 100000000) false)))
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
                  Tree.localLeaf)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  Tree.localLeaf))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRLRTree : Tree :=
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
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))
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
                  Tree.localLeaf)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRLR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-93 / 512), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRRTree : Tree :=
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
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (147 / 256), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (147 / 256), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (147 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (147 / 256), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRRTree : Tree :=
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
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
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
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-192 / 149) false)))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-48 / 37) false)
                              (Tree.witness (25000000 / 5300587) true))
                            (Tree.split
                              (Tree.witness (-192 / 149) false)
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
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (-48 / 37) false)))))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-48 / 37) false))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRRLRL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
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
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 38852541) false))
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

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (192 / 41) true))
            (Tree.witness (5 / 32) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (-5 / 8) true))
    (Tree.split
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (192 / 41) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-119 / 192) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (192 / 41) true))))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (192 / 41) true))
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
                          (Tree.witness (32 / 7) true)
                          (Tree.witness (-119 / 192) true)))
                      (Tree.witness (29 / 192) false)))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-5 / 8) true)))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.split
                          (Tree.witness (-121 / 192) true)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-5 / 8) true)))
                  (Tree.witness (-119 / 192) true))))
            (Tree.witness (-5 / 8) true))))
      (Tree.witness (-13 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-5 / 8) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-64 / 49) false))
                      (Tree.witness (-5 / 8) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-5 / 8) true))))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 8) true)
                        (Tree.split
                          (Tree.witness (-121 / 192) true)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-121 / 192) true))))))
            (Tree.witness (-48 / 37) false))))
      (Tree.witness (-13 / 48) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-9 / 32) true))
              (Tree.witness (-64 / 49) false))
            (Tree.witness (-119 / 192) true)))))
    (Tree.witness (-64 / 49) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (71 / 128), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (71 / 128), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (71 / 128), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-119 / 192) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.witness (-5 / 8) true))
        (Tree.witness (-5 / 8) true))
      (Tree.witness (-5 / 8) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-53 / 192) true))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-119 / 192) true))
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-53 / 192) true))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (-5 / 8) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-121 / 192) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-61 / 96) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-64 / 49) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-64 / 49) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-96 / 73) false))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-64 / 49) false))
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-13 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (32 / 7) true))
        (Tree.witness (-64 / 49) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-53 / 192) true)))))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-121 / 192) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-96 / 73) false))))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-5 / 8) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-53 / 192) true))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-53 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (32 / 7) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-5 / 8) true)))
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-64 / 49) false))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.witness (-119 / 192) true)))
    (Tree.witness (-96 / 73) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRLLTree : Tree :=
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
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-13 / 48) true))
            (Tree.witness (-5 / 8) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-119 / 192) true))
        (Tree.witness (-5 / 8) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true))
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

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-5 / 8) true))
        (Tree.witness (-5 / 8) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (71 / 128), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (71 / 128), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (71 / 128), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRRTree : Tree :=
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
                  (Tree.witness (-53 / 192) true))
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-119 / 192) true))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-5 / 8) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-5 / 8) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-13 / 48) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (32 / 7) true))
                    (Tree.witness (-119 / 192) true))))
              (Tree.witness (-121 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true)))))
    (Tree.witness (-121 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.witness (-121 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-121 / 192) true)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (-96 / 73) false))
                        (Tree.witness (-5 / 8) true)))))
                (Tree.witness (-64 / 49) false))
              (Tree.witness (-48 / 37) false))))
        (Tree.witness (-13 / 48) true))
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-64 / 49) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-5 / 8) true)))
          (Tree.witness (-96 / 73) false))
        (Tree.witness (-121 / 192) true))
      (Tree.witness (-121 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-13 / 48) true))
      (Tree.witness (-64 / 49) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-13 / 48) true)))
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-64 / 49) false)))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 49) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-96 / 73) false)))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.witness (-53 / 192) true))
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-13 / 48) true)))
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-5 / 8) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-13 / 48) true)))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-121 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.witness (32 / 7) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (32 / 7) true)))))
            (Tree.witness (-64 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-13 / 48) true)))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-5 / 8) true)))
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (141 / 256), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (141 / 256), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-121 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-96 / 73) false))
            (Tree.witness (-119 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-5 / 8) true))))
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-121 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (141 / 256), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (141 / 256), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (141 / 256), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (141 / 256), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRLTree : Tree :=
  (Tree.witness (-96 / 73) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-64 / 49) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-96 / 73) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-17 / 64) true))
    (Tree.witness (-96 / 73) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-96 / 73) false))
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (-5 / 8) true)))))
                (Tree.witness (-96 / 73) false))
              (Tree.witness (-64 / 49) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (7 / 48) false))
              (Tree.witness (-96 / 73) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-121 / 192) true)))
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (-121 / 192) true)))
                    (Tree.witness (-5 / 8) true))))
              (Tree.witness (-121 / 192) true))))
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-96 / 73) false))))
        (Tree.witness (-13 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-96 / 73) false))
              (Tree.witness (-5 / 8) true)))))
      (Tree.witness (-96 / 73) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRRTree : Tree :=
  (Tree.witness (-64 / 49) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRLTree : Tree :=
  (Tree.split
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
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-121 / 192) true)))
                (Tree.witness (7 / 48) false))
              (Tree.witness (-121 / 192) true)))
          (Tree.witness (7 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.witness (7 / 48) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-121 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-96 / 73) false))
              (Tree.witness (-119 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-5 / 8) true))))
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (7 / 48) false))
              (Tree.witness (-121 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLLTree : Tree :=
  (Tree.witness (-121 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-121 / 192) true)))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-5 / 8) true)))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-121 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.witness (-13 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-5 / 8) true)))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-5 / 8) true))))
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-53 / 192) true))
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-121 / 192) true))))))
      (Tree.split
        (Tree.witness (-5 / 8) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLRL : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-41 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.witness (-53 / 192) true))
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-5 / 8) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-121 / 192) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLRR : Exterior false true false (⟨(-41 / 256), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-41 / 256), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-41 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-41 / 256), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRLTree : Tree :=
  (Tree.witness (7 / 48) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (7 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-13 / 48) true))
                (Tree.witness (-5 / 8) true)))))
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true))))
            (Tree.witness (7 / 48) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-121 / 192) true)))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-96 / 73) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-121 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRRL : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-41 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-121 / 192) true)))
        (Tree.witness (9 / 64) false)))
    (Tree.split
      (Tree.witness (7 / 48) false)
      (Tree.witness (-121 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRRR : Exterior false true false (⟨(-41 / 256), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-41 / 256), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-41 / 256), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-41 / 256), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-96 / 73) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-61 / 96) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.witness (-121 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRR

end CFM.Six.PhaseCover
