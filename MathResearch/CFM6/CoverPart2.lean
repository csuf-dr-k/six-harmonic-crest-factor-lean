module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0LRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 113) false)
        (Tree.split
          (Tree.witness (192 / 115) false)
          (Tree.split
            (Tree.witness (48 / 29) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 19) false)
                  (Tree.split
                    (Tree.witness (64 / 39) false)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (37 / 64) false)
                        (Tree.witness (96 / 23) true)))))
                (Tree.witness (96 / 61) false))
              (Tree.witness (48 / 29) false)))))
      (Tree.witness (16 / 11) false))
    (Tree.witness (192 / 125) false))

private theorem cover0LRLRLLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover0LRLRLLLLTree (by decide +kernel)

private def cover0LRLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (12 / 7) false)
      (Tree.split
        (Tree.witness (48 / 29) false)
        (Tree.witness (64 / 39) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 109) false)
              (Tree.witness (-9 / 16) true))
            (Tree.witness (-53 / 96) true))
          (Tree.witness (32 / 19) false))
        (Tree.split
          (Tree.split
            (Tree.witness (107 / 192) false)
            (Tree.split
              (Tree.witness (192 / 113) false)
              (Tree.witness (-13 / 24) true)))
          (Tree.witness (192 / 115) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 113) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 16) false)
                    (Tree.witness (192 / 113) false))
                  (Tree.witness (107 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.witness (32 / 19) false))
                  (Tree.witness (107 / 192) false))
                (Tree.witness (37 / 64) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 39) false)
                (Tree.split
                  (Tree.witness (192 / 119) false)
                  (Tree.witness (41 / 192) true)))
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-101 / 192) true)
                    (Tree.witness (8 / 5) false))
                  (Tree.witness (13 / 24) false)))))
          (Tree.witness (192 / 121) false))
        (Tree.split
          (Tree.witness (13 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 19) false)
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.witness (37 / 64) false)))
            (Tree.witness (192 / 121) false))))))

private theorem cover0LRLRLLLRLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover0LRLRLLLRLLTree (by decide +kernel)

private def cover0LRLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 65) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 39) false)
            (Tree.witness (-109 / 192) true))
          (Tree.witness (192 / 121) false)))
      (Tree.split
        (Tree.witness (192 / 131) false)
        (Tree.split
          (Tree.witness (31 / 192) true)
          (Tree.witness (192 / 125) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-109 / 192) true)
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.witness (8 / 5) false)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-103 / 192) true)
          (Tree.witness (64 / 43) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 16) true)
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.witness (11 / 64) true)))
            (Tree.witness (-109 / 192) true))
          (Tree.witness (192 / 133) false)))))

private theorem cover0LRLRLLLRLR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover0LRLRLLLRLRTree (by decide +kernel)


private theorem cover0LRLRLLLRL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0LRLRLLLRLL) (hr.symm ▸ cover0LRLRLLLRLR)

private def cover0LRLRLLLRRTree : Tree :=
  (Tree.witness (64 / 43) false)

private theorem cover0LRLRLLLRR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover0LRLRLLLRRTree (by decide +kernel)


private theorem cover0LRLRLLLR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0LRLRLLLRL) (hr.symm ▸ cover0LRLRLLLRR)


private theorem cover0LRLRLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0LRLRLLLL) (hr.symm ▸ cover0LRLRLLLR)

private def cover0LRLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 115) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 19) false)
              (Tree.split
                (Tree.witness (32 / 19) false)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (13 / 64) true))))
            (Tree.witness (8 / 5) false))
          (Tree.witness (192 / 115) false)))
      (Tree.split
        (Tree.witness (96 / 61) false)
        (Tree.split
          (Tree.witness (5 / 24) true)
          (Tree.witness (192 / 121) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (4) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (43 / 192) true)
                    (Tree.witness (64 / 15) true)))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (55 / 96) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (19 / 32) false))
                (Tree.witness (19 / 32) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.split
                  (Tree.witness (8 / 5) false)
                  (Tree.witness (19 / 96) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 61) false)
                  (Tree.split
                    (Tree.witness (113 / 192) false)
                    (Tree.witness (192 / 121) false)))
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.split
                    (Tree.witness (13 / 64) true)
                    (Tree.witness (4) true))))))
          (Tree.witness (48 / 13) true)))
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 17) true)
                  (Tree.witness (35 / 192) true))
                (Tree.witness (3 / 16) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (13 / 24) false))
                (Tree.witness (13 / 24) false))))
          (Tree.witness (192 / 47) true)))))

private theorem cover0LRLRLLRLLL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover0LRLRLLRLLLTree (by decide +kernel)

private def cover0LRLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 67) false)
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 65) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.witness (-23 / 48) true))
            (Tree.witness (-17 / 32) true))
          (Tree.witness (3 / 2) false)))
      (Tree.split
        (Tree.witness (96 / 67) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 131) false)
                  (Tree.witness (17 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 64) true)
                    (Tree.witness (48 / 13) true))
                  (Tree.witness (31 / 192) true))))
            (Tree.witness (4 / 3) false))
          (Tree.witness (16 / 11) false)))))

private theorem cover0LRLRLLRLLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover0LRLRLLRLLRTree (by decide +kernel)


private theorem cover0LRLRLLRLL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0LRLRLLRLLL) (hr.symm ▸ cover0LRLRLLRLLR)

private def cover0LRLRLLRLRTree : Tree :=
  (Tree.witness (192 / 131) false)

private theorem cover0LRLRLLRLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover0LRLRLLRLRTree (by decide +kernel)


private theorem cover0LRLRLLRL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0LRLRLLRLL) (hr.symm ▸ cover0LRLRLLRLR)

private def cover0LRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 64) true)
          (Tree.witness (96 / 59) false))
        (Tree.split
          (Tree.witness (1 / 6) true)
          (Tree.witness (8 / 5) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (37 / 192) true))
                (Tree.witness (7 / 12) false)))
            (Tree.witness (35 / 192) true)))
        (Tree.witness (1 / 6) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (109 / 192) false)
            (Tree.split
              (Tree.witness (19 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 64) true)
                    (Tree.split
                      (Tree.witness (53 / 96) false)
                      (Tree.witness (48 / 31) false)))
                  (Tree.witness (101 / 192) false))
                (Tree.witness (5 / 24) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 39) false)
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (37 / 64) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (53 / 96) false)
                    (Tree.split
                      (Tree.witness (113 / 192) false)
                      (Tree.witness (96 / 61) false))))
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (107 / 192) false))))
            (Tree.split
              (Tree.witness (192 / 121) false)
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.split
                  (Tree.witness (48 / 13) true)
                  (Tree.split
                    (Tree.witness (101 / 192) false)
                    (Tree.witness (32 / 21) false)))))))
        (Tree.split
          (Tree.witness (101 / 192) false)
          (Tree.split
            (Tree.witness (9 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 119) false)
                (Tree.witness (11 / 64) true))
              (Tree.witness (35 / 64) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (103 / 192) false)
          (Tree.split
            (Tree.witness (115 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 41) false)
                  (Tree.witness (17 / 96) true))
                (Tree.split
                  (Tree.witness (192 / 53) true)
                  (Tree.witness (31 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (17 / 32) false))
                (Tree.witness (35 / 64) false)))))
        (Tree.witness (101 / 192) false))))

private theorem cover0LRLRLLRRLL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover0LRLRLLRRLLTree (by decide +kernel)

private def cover0LRLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) true)
          (Tree.witness (192 / 127) false))
        (Tree.witness (15679283 / 100000000) true))
      (Tree.witness (15679283 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) true)
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (11 / 64) true)))
            (Tree.witness (-35 / 64) true))
          (Tree.witness (96 / 67) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (15679283 / 100000000) true)))
            (Tree.witness (29 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (1 / 6) true))
                (Tree.split
                  (Tree.witness (192 / 133) false)
                  (Tree.witness (15679283 / 100000000) true))))
            (Tree.witness (48 / 35) false)))
        (Tree.witness (15679283 / 100000000) true))))

private theorem cover0LRLRLLRRLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover0LRLRLLRRLRTree (by decide +kernel)


private theorem cover0LRLRLLRRL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0LRLRLLRRLL) (hr.symm ▸ cover0LRLRLLRRLR)

private def cover0LRLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 125) false)
    (Tree.split
      (Tree.witness (64 / 43) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 125) false)
            (Tree.split
              (Tree.witness (32 / 21) false)
              (Tree.witness (109 / 192) false)))
          (Tree.witness (192 / 125) false))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 43) false)
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (19 / 32) false))))
          (Tree.witness (3 / 2) false)))))

private theorem cover0LRLRLLRRRLL : Exterior true true true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover0LRLRLLRRRLLTree (by decide +kernel)

private def cover0LRLRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 41) false)
          (Tree.witness (192 / 53) true))
        (Tree.witness (192 / 125) false))
      (Tree.witness (192 / 133) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 12) false)
                  (Tree.witness (48 / 31) false))
                (Tree.witness (64 / 43) false))
              (Tree.split
                (Tree.witness (13 / 24) false)
                (Tree.witness (-145 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 96) false)
                (Tree.split
                  (Tree.witness (7 / 12) false)
                  (Tree.witness (96 / 67) false)))
              (Tree.witness (13 / 24) false))))
        (Tree.split
          (Tree.witness (64 / 41) false)
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.witness (13 / 24) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.witness (-53 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 133) false)
                    (Tree.witness (-13 / 16) true))
                  (Tree.witness (16 / 11) false))
                (Tree.split
                  (Tree.witness (-53 / 64) true)
                  (Tree.witness (192 / 133) false)))
              (Tree.witness (-13 / 16) true))))
        (Tree.witness (192 / 131) false))))

private theorem cover0LRLRLLRRRLRL : Exterior true true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 cover0LRLRLLRRRLRLTree (by decide +kernel)

private def cover0LRLRLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 17) true)
        (Tree.split
          (Tree.witness (192 / 127) false)
          (Tree.witness (48 / 13) true)))
      (Tree.witness (64 / 19) true))
    (Tree.split
      (Tree.split
        (Tree.witness (37 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 21) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.witness (64 / 43) false))
              (Tree.witness (15679283 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 48) false)
                (Tree.witness (64 / 45) false))
              (Tree.witness (33 / 64) false))
            (Tree.witness (101 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (119 / 192) false)
                  (Tree.witness (64 / 43) false))
                (Tree.witness (192 / 137) false))
              (Tree.split
                (Tree.witness (9 / 16) false)
                (Tree.split
                  (Tree.witness (-41 / 48) true)
                  (Tree.witness (192 / 133) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 96) false)
                (Tree.split
                  (Tree.witness (115 / 192) false)
                  (Tree.witness (24 / 17) false)))
              (Tree.witness (107 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 32) false)
                (Tree.split
                  (Tree.witness (5 / 8) false)
                  (Tree.split
                    (Tree.witness (64 / 45) false)
                    (Tree.witness (192 / 55) true))))
              (Tree.witness (9 / 16) false))
            (Tree.witness (37 / 64) false)))
        (Tree.split
          (Tree.witness (96 / 67) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 67) false)
              (Tree.split
                (Tree.witness (35 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 11) false)
                    (Tree.witness (107 / 192) false))
                  (Tree.witness (16 / 11) false))))
            (Tree.split
              (Tree.witness (96 / 29) true)
              (Tree.witness (13 / 24) false)))))))

private theorem cover0LRLRLLRRRLRR : Exterior true true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 cover0LRLRLLRRRLRRTree (by decide +kernel)


private theorem cover0LRLRLLRRRLR : Exterior true true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover0LRLRLLRRRLRL) (hr.symm ▸ cover0LRLRLLRRRLRR)


private theorem cover0LRLRLLRRRL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0LRLRLLRRRLL) (hr.symm ▸ cover0LRLRLLRRRLR)

private def cover0LRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 65) false)
    (Tree.split
      (Tree.witness (16 / 11) false)
      (Tree.split
        (Tree.witness (192 / 133) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.witness (96 / 67) false)
                  (Tree.witness (15679283 / 100000000) true))))
            (Tree.witness (13 / 96) true))
          (Tree.witness (64 / 45) false)))))

private theorem cover0LRLRLLRRRR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 cover0LRLRLLRRRRTree (by decide +kernel)


private theorem cover0LRLRLLRRR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0LRLRLLRRRL) (hr.symm ▸ cover0LRLRLLRRRR)


private theorem cover0LRLRLLRR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0LRLRLLRRL) (hr.symm ▸ cover0LRLRLLRRR)


private theorem cover0LRLRLLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0LRLRLLRL) (hr.symm ▸ cover0LRLRLLRR)


private theorem cover0LRLRLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0LRLRLLL) (hr.symm ▸ cover0LRLRLLR)

public theorem cover0LRLRLL_checked : Exterior true true true (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover0LRLRLL
private def cover5LLRRRRRRRLRLLLLLLLLLTree : Tree :=
  (Tree.witness (-96 / 77) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLL
private def cover5LLRRRRRRRLRLLLLLLLLRLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLLRRLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (64 / 13) true))
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 19) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (24 / 5) true)))
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-192 / 73) true)
                        (Tree.witness (25000000 / 5300587) true))))))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRRLTree : Tree :=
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-29 / 48) true)))
                (Tree.witness (-192 / 151) false))
              (Tree.witness (-50000000 / 18699419) true))))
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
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
                  (Tree.split
                    (Tree.witness (-32 / 25) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.split
                                (Tree.witness (-50000000 / 18699419) true)
                                (Tree.witness (25000000 / 5300587) true)))))
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true)))
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true))))))
              (Tree.witness (-50000000 / 18699419) true))))))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true))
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
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-32 / 25) false)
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRRLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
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
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-50000000 / 18699419) true)
                                (Tree.witness (25000000 / 5300587) true))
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
                            (Tree.witness (-25 / 96) true)))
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
                            (Tree.split
                              (Tree.witness (-50000000 / 18699419) true)
                              (Tree.split
                                (Tree.witness (-50000000 / 18699419) true)
                                (Tree.split
                                  (Tree.split
                                    (Tree.split
                                      (Tree.witness (-50000000 / 38852541) false)
                                      (Tree.witness (25000000 / 5300587) true))
                                    (Tree.split
                                      (Tree.witness (15679283 / 100000000) false)
                                      (Tree.split
                                        (Tree.witness (25000000 / 5300587) true)
                                        (Tree.witness (15679283 / 100000000) false))))
                                  (Tree.witness (-50000000 / 18699419) true))))
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-50000000 / 18699419) true))))))
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-50000000 / 18699419) true)))))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-50000000 / 18699419) true))))))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-50000000 / 38852541) false))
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
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-50000000 / 18699419) true))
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
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-50000000 / 38852541) false))))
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
                          (Tree.witness (25000000 / 5300587) true)))))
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
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLRTree : Tree :=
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (-50000000 / 18699419) true))
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-50000000 / 38852541) false))
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-50000000 / 38852541) false)))))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (15679283 / 100000000) false))))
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))))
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
                    (Tree.witness (-50000000 / 38852541) false))))))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRLRRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLLLTree : Tree :=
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true))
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
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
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
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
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
    (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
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
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-53 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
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
                (Tree.witness (-13 / 48) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-53 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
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
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true)))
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
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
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
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRL_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRRRL
private def cover5LLRRRRRRRLRLLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-17 / 48) true))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-29 / 48) true)))
          (Tree.witness (-64 / 49) false))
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
                    (Tree.witness (-113 / 192) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-17 / 48) true)))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-64 / 23) true)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.witness (-64 / 49) false))))
          (Tree.witness (-3 / 8) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-43 / 96) true))
        (Tree.witness (-48 / 17) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-192 / 145) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-1 / 3) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-43 / 96) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.witness (48 / 11) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-71 / 192) true)))))
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 96) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-3 / 8) true)))
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-73 / 192) true))))))
          (Tree.witness (-25 / 64) true)))
      (Tree.split
        (Tree.witness (-25 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-96 / 35) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-5 / 12) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-15 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-11 / 32) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-73 / 192) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-65 / 192) true))))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-17 / 48) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-35 / 96) true)))
      (Tree.split
        (Tree.witness (-55 / 96) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-3 / 8) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.split
                          (Tree.witness (-192 / 71) true)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-4 / 3) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-192 / 145) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-127 / 192) true))))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLRRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-11 / 32) true))
                  (Tree.witness (-192 / 145) false))
                (Tree.witness (-192 / 149) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-96 / 73) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-5 / 16) true))
                  (Tree.witness (-4 / 3) false))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-96 / 73) false))))
          (Tree.split
            (Tree.witness (192 / 115) false)
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.witness (32 / 7) true))))
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.witness (192 / 119) false)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-64 / 47) false)))))))
      (Tree.witness (-192 / 143) false)))

private theorem cover5LLRRRRRRRLRLLLRLRRRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-64 / 49) false))))
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-1 / 3) true)))
          (Tree.witness (-192 / 145) false)))
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1 / 3) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 8) true)
                        (Tree.witness (-21 / 64) true))
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (-61 / 192) true)))
                    (Tree.witness (-192 / 145) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-21 / 64) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-61 / 192) true)))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-65 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-1 / 3) true))))))
    (Tree.witness (-23 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-64 / 49) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.witness (-64 / 23) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 73) false)
                        (Tree.witness (-5 / 16) true))
                      (Tree.witness (-192 / 143) false))
                    (Tree.witness (-96 / 73) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-192 / 143) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-5 / 16) true))
                      (Tree.split
                        (Tree.witness (-31 / 48) true)
                        (Tree.witness (-59 / 192) true)))
                    (Tree.witness (-61 / 96) true))))
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-192 / 145) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 143) false)
                        (Tree.witness (-29 / 96) true))
                      (Tree.split
                        (Tree.witness (-4 / 3) false)
                        (Tree.witness (-29 / 96) true)))
                    (Tree.witness (-4 / 3) false))))
              (Tree.witness (-61 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-5 / 16) true))
            (Tree.witness (-96 / 71) false)))))
    (Tree.witness (-65 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 145) false)
      (Tree.witness (-35 / 96) true))
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.witness (-21 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-61 / 192) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (48 / 11) true)))
          (Tree.witness (-61 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-4 / 3) false))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (48 / 11) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-192 / 145) false)))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 43) true))
        (Tree.witness (-192 / 143) false))))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-5 / 16) true)
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-121 / 192) true))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1 / 3) true)))))
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1 / 3) true)))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (48 / 11) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRRRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 32) true)
      (Tree.witness (48 / 11) true))
    (Tree.split
      (Tree.witness (-67 / 192) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-35 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRRRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-192 / 145) false)))
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-192 / 143) false)))))
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-4 / 3) false))))))
      (Tree.witness (-96 / 73) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (-21 / 32) true)))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-192 / 143) false))
              (Tree.witness (48 / 11) true)))))
      (Tree.witness (-4 / 3) false)))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRRRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-31 / 48) true))))
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.witness (-192 / 143) false))
                    (Tree.witness (-125 / 192) true))))))
          (Tree.witness (-96 / 73) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (-125 / 192) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-61 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-61 / 96) true)))
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (-31 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (-61 / 192) true)))))
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-31 / 96) true)))
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-5 / 16) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 71) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-125 / 192) true)))
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-96 / 71) false))
                  (Tree.witness (-21 / 32) true)))
              (Tree.witness (-31 / 48) true))))
        (Tree.witness (-21 / 32) true))
      (Tree.witness (-127 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-29 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-192 / 143) false)))
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.split
                      (Tree.witness (-21 / 32) true)
                      (Tree.witness (-59 / 192) true))))))
            (Tree.witness (-61 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-96 / 71) false))))
            (Tree.witness (-5 / 16) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.witness (-5 / 16) true))
          (Tree.split
            (Tree.witness (-4 / 3) false)
            (Tree.witness (-59 / 192) true)))))
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-61 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-59 / 192) true))
                    (Tree.split
                      (Tree.witness (-21 / 32) true)
                      (Tree.witness (-29 / 96) true)))
                  (Tree.witness (-21 / 32) true)))
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-21 / 32) true)))
            (Tree.witness (-5 / 16) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 32) true)
            (Tree.witness (-59 / 192) true))
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.witness (-29 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-21 / 64) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-125 / 192) true)
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-31 / 96) true))
              (Tree.witness (-96 / 71) false))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-31 / 48) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (21 / 32), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (21 / 32), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (21 / 32), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRRRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (48 / 11) true))))
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-21 / 32) true))))
      (Tree.split
        (Tree.witness (-21 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 15) true)
                        (Tree.witness (-125 / 192) true))
                      (Tree.witness (-125 / 192) true)))
                  (Tree.witness (64 / 15) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (96 / 23) true))
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-29 / 96) true)
                        (Tree.witness (-192 / 143) false))
                      (Tree.witness (64 / 15) true))))))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.witness (-125 / 192) true)))))
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-125 / 192) true)))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRRRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31 / 96) true)
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-4 / 3) false))
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-11 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (64 / 15) true)))
            (Tree.witness (-21 / 64) true)))))
    (Tree.split
      (Tree.witness (-61 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (48 / 11) true)))
            (Tree.witness (-65 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-65 / 192) true))))
                (Tree.witness (48 / 11) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-67 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-96 / 71) false))
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-96 / 71) false))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 48) true)
                      (Tree.witness (-65 / 192) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-61 / 192) true)
                          (Tree.witness (-21 / 32) true))
                        (Tree.witness (-21 / 32) true))
                      (Tree.witness (-21 / 64) true)))
                  (Tree.split
                    (Tree.witness (-41 / 64) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-21 / 64) true))))
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1 / 3) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (11 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (11 / 16), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.witness (-192 / 145) false))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (-23 / 64) true)))
            (Tree.witness (-192 / 143) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 48) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-71 / 192) true)))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (-192 / 145) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-1 / 3) true))
              (Tree.witness (-96 / 71) false))
            (Tree.witness (-192 / 145) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-71 / 192) true))
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-17 / 48) true)))
            (Tree.witness (-192 / 143) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-11 / 32) true))
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (-60607241 / 100000000) true))))))
            (Tree.witness (-64 / 47) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRRRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRRRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (5 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (5 / 8), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRR

end CFM.Six.PhaseCover
