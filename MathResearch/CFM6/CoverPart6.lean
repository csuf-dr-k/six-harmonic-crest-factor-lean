module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0LRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 3) true)
        (Tree.split
          (Tree.witness (-48 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-12) true)
                  (Tree.split
                    (Tree.witness (-95 / 192) true)
                    (Tree.split
                      (Tree.witness (-1 / 2) true)
                      (Tree.witness (-192 / 17) true))))
                (Tree.witness (-64 / 5) true)))
            (Tree.witness (-32 / 3) true))))
      (Tree.witness (-192 / 11) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (-64 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-49 / 96) true)
                      (Tree.witness (15679283 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) true))
                  (Tree.split
                    (Tree.witness (-47 / 96) true)
                    (Tree.witness (15679283 / 100000000) true)))
                (Tree.witness (-192 / 11) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.witness (-109 / 192) true)))
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.witness (-192 / 5) true)))))
        (Tree.split
          (Tree.witness (-15 / 32) true)
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 11) true)
                  (Tree.split
                    (Tree.witness (-96 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 7) true)
                        (Tree.witness (-1 / 2) true))
                      (Tree.witness (-64 / 3) true))))
                (Tree.witness (-96 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 32) true)
                      (Tree.split
                        (Tree.witness (-96 / 7) true)
                        (Tree.witness (-49 / 96) true)))
                    (Tree.witness (15679283 / 100000000) true))
                  (Tree.split
                    (Tree.witness (-101 / 192) true)
                    (Tree.witness (7 / 64) true)))
                (Tree.witness (-103 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 7) true)
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.witness (-24) true)))
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.witness (-192 / 5) true))))))

private theorem cover0LRRLRLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover0LRRLRLLLTree (by decide +kernel)

private def cover0LRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 64) true)
                  (Tree.split
                    (Tree.witness (-96 / 5) true)
                    (Tree.witness (19 / 192) true)))
                (Tree.witness (-16) true)))
            (Tree.split
              (Tree.witness (-96 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64) true)
                  (Tree.split
                    (Tree.witness (-24) true)
                    (Tree.split
                      (Tree.witness (5 / 48) true)
                      (Tree.witness (192) true))))
                (Tree.witness (-192 / 11) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 13) true)
                  (Tree.witness (-95 / 192) true))
                (Tree.witness (-103 / 192) true)))
            (Tree.witness (-192 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 7) true)
                        (Tree.witness (5 / 48) true))
                      (Tree.witness (-32) true))
                    (Tree.witness (7 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (47 / 96) false)
                      (Tree.witness (91 / 192) false))
                    (Tree.witness (91 / 192) false)))
                (Tree.witness (-192 / 7) true)))
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 5) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-24) true)
                        (Tree.witness (3 / 32) true))
                      (Tree.split
                        (Tree.witness (-192 / 7) true)
                        (Tree.witness (7 / 64) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 5) true)
                        (Tree.witness (27 / 64) false))
                      (Tree.witness (192) true))
                    (Tree.split
                      (Tree.witness (91 / 192) false)
                      (Tree.split
                        (Tree.witness (-48) true)
                        (Tree.witness (27 / 64) false)))))
                (Tree.witness (-192 / 7) true))))))
      (Tree.witness (-24) true)))

private theorem cover0LRRLRLLR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover0LRRLRLLRTree (by decide +kernel)


private theorem cover0LRRLRLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0LRRLRLLL) (hr.symm ▸ cover0LRRLRLLR)

private def cover0LRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 64) true)
                    (Tree.witness (15679283 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) true)))
              (Tree.witness (-96 / 7) true)))
          (Tree.witness (-192 / 17) true))
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 16) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.witness (127 / 192) false)))
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.witness (-96 / 7) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-12) true)
                (Tree.witness (67 / 96) false))
              (Tree.witness (47 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (2 / 3) false)
                      (Tree.witness (1 / 6) true))
                    (Tree.witness (-12) true))
                  (Tree.witness (15679283 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 48) false)
                    (Tree.split
                      (Tree.witness (-192 / 17) true)
                      (Tree.split
                        (Tree.witness (31 / 192) true)
                        (Tree.witness (-64 / 5) true))))
                  (Tree.witness (39 / 64) false)))
              (Tree.split
                (Tree.witness (-96 / 5) true)
                (Tree.split
                  (Tree.witness (-16) true)
                  (Tree.witness (41 / 64) false)))))
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 7) true)
                (Tree.split
                  (Tree.witness (-64 / 5) true)
                  (Tree.split
                    (Tree.witness (39 / 64) false)
                    (Tree.witness (-16) true))))
              (Tree.witness (-64 / 5) true))))
        (Tree.split
          (Tree.witness (31 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 17) true)
                (Tree.witness (43 / 64) false))
              (Tree.witness (-64 / 5) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.witness (9 / 16) false))
              (Tree.witness (-64 / 3) true))))))
    (Tree.split
      (Tree.witness (-192 / 5) true)
      (Tree.split
        (Tree.witness (-192 / 7) true)
        (Tree.witness (145 / 192) false))))

private theorem cover0LRRLRLRLL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover0LRRLRLRLLTree (by decide +kernel)

private def cover0LRRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (-16) true))
                (Tree.witness (15679283 / 100000000) true))))
          (Tree.witness (15679283 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) true)
            (Tree.witness (-192 / 11) true))
          (Tree.witness (15679283 / 100000000) true)))
      (Tree.witness (15679283 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (15679283 / 100000000) true))
                (Tree.witness (15679283 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 96) true)
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.witness (25 / 192) true)))
              (Tree.witness (-49 / 96) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) true)
            (Tree.witness (-107 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) true)
                      (Tree.witness (-192 / 13) true))
                    (Tree.witness (15679283 / 100000000) true))
                  (Tree.split
                    (Tree.witness (-192 / 11) true)
                    (Tree.witness (15679283 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) true)))
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.split
                (Tree.witness (-96 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 11) true)
                    (Tree.witness (5 / 48) true))
                  (Tree.witness (-24) true)))))
          (Tree.witness (19 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 8) false)
          (Tree.witness (15679283 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) true)
            (Tree.split
              (Tree.witness (17 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) true)
                  (Tree.split
                    (Tree.witness (-96 / 5) true)
                    (Tree.witness (5 / 64) true)))
                (Tree.witness (17 / 192) true))))
          (Tree.witness (15679283 / 100000000) true)))))

private theorem cover0LRRLRLRLRL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover0LRRLRLRLRLTree (by decide +kernel)

private def cover0LRRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.split
                  (Tree.witness (-13 / 24) true)
                  (Tree.witness (-64 / 3) true))))
            (Tree.witness (5 / 6) false))
          (Tree.witness (-9 / 16) true))
        (Tree.split
          (Tree.witness (-64 / 3) true)
          (Tree.split
            (Tree.witness (3 / 32) true)
            (Tree.witness (-64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (21 / 32) false)
                  (Tree.witness (-192 / 5) true))
                (Tree.witness (15679283 / 100000000) true)))
            (Tree.witness (131 / 192) false))
          (Tree.split
            (Tree.witness (15679283 / 100000000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.witness (15679283 / 100000000) true)))))
        (Tree.split
          (Tree.witness (-32) true)
          (Tree.witness (13 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.witness (-192 / 7) true)))
              (Tree.witness (-109 / 192) true))
            (Tree.witness (49 / 64) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (-192 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.witness (5 / 64) true))
              (Tree.witness (-109 / 192) true))
            (Tree.witness (96) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 48) false)
          (Tree.witness (-107 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.witness (29 / 48) false)))
            (Tree.witness (-64) true))
          (Tree.split
            (Tree.witness (5 / 64) true)
            (Tree.split
              (Tree.witness (17 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192) true))
                (Tree.witness (17 / 192) true))))))))

private theorem cover0LRRLRLRLRR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover0LRRLRLRLRRTree (by decide +kernel)


private theorem cover0LRRLRLRLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0LRRLRLRLRL) (hr.symm ▸ cover0LRRLRLRLRR)


private theorem cover0LRRLRLRL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover0LRRLRLRLL) (hr.symm ▸ cover0LRRLRLRLR)

private def cover0LRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 5) true)
      (Tree.split
        (Tree.witness (-192 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 3) true)
                (Tree.split
                  (Tree.witness (-96 / 37) false)
                  (Tree.split
                    (Tree.witness (17 / 32) false)
                    (Tree.witness (-50000000 / 18699419) false))))
              (Tree.witness (-16) true)))
          (Tree.witness (-192 / 71) false))))
    (Tree.witness (-96 / 5) true))

private theorem cover0LRRLRLRRL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover0LRRLRLRRLTree (by decide +kernel)

private def cover0LRRLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 8) true)
          (Tree.witness (-192 / 13) true))
        (Tree.witness (1 / 12) true))
      (Tree.split
        (Tree.witness (-192 / 7) true)
        (Tree.witness (3 / 32) true)))
    (Tree.split
      (Tree.witness (17 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 192) true)
          (Tree.witness (-24) true))
        (Tree.witness (13 / 192) true))))

private theorem cover0LRRLRLRRRLL : Exterior true true true (⟨(-1), (-3 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-3 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover0LRRLRLRRRLLTree (by decide +kernel)

private def cover0LRRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.witness (7 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 13) true)
                  (Tree.witness (1 / 2) false))
                (Tree.witness (-32) true))
              (Tree.split
                (Tree.witness (25 / 48) false)
                (Tree.split
                  (Tree.witness (-24) true)
                  (Tree.witness (5 / 48) true)))))
          (Tree.witness (-96 / 5) true))
        (Tree.split
          (Tree.witness (5 / 48) true)
          (Tree.split
            (Tree.witness (7 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 3) true)
                  (Tree.witness (13 / 192) true))
                (Tree.witness (-64) true))
              (Tree.witness (7 / 96) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (23 / 48) false))
                (Tree.witness (192) true))))
          (Tree.witness (-64 / 3) true))
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 48) true)
            (Tree.witness (11 / 24) false))
          (Tree.split
            (Tree.witness (-96) true)
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.split
                (Tree.witness (5 / 64) true)
                (Tree.witness (192) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 64) true)
          (Tree.split
            (Tree.witness (3 / 32) true)
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.split
                (Tree.witness (1 / 12) true)
                (Tree.witness (-48) true)))))
        (Tree.witness (7 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (97 / 192) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (5 / 48) true)))
              (Tree.witness (23 / 48) false)))
          (Tree.witness (-192 / 5) true))
        (Tree.witness (1 / 12) true))))

private theorem cover0LRRLRLRRRLR : Exterior true true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover0LRRLRLRRRLRTree (by decide +kernel)


private theorem cover0LRRLRLRRRL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0LRRLRLRRRLL) (hr.symm ▸ cover0LRRLRLRRRLR)

private def cover0LRRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192) true)
    (Tree.split
      (Tree.witness (-48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-32) true)
          (Tree.split
            (Tree.witness (11 / 192) true)
            (Tree.witness (192) true)))
        (Tree.witness (192) true))))

private theorem cover0LRRLRLRRRR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover0LRRLRLRRRRTree (by decide +kernel)


private theorem cover0LRRLRLRRR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0LRRLRLRRRL) (hr.symm ▸ cover0LRRLRLRRRR)


private theorem cover0LRRLRLRR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover0LRRLRLRRL) (hr.symm ▸ cover0LRRLRLRRR)


private theorem cover0LRRLRLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0LRRLRLRL) (hr.symm ▸ cover0LRRLRLRR)


private theorem cover0LRRLRL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0LRRLRLL) (hr.symm ▸ cover0LRRLRLR)

private def cover0LRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-97 / 192) true)
            (Tree.witness (-32 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 17) true)
                  (Tree.witness (-91 / 192) true))
                (Tree.witness (-96 / 7) true))
              (Tree.witness (-47 / 96) true))
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 5) true)
                  (Tree.witness (-48 / 19) false))
                (Tree.witness (-96 / 7) true)))))
        (Tree.split
          (Tree.witness (-1 / 2) true)
          (Tree.split
            (Tree.witness (-97 / 192) true)
            (Tree.witness (-50000000 / 18699419) false))))
      (Tree.split
        (Tree.witness (-192 / 7) true)
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-32) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 32) true)
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-97 / 192) true)
                    (Tree.split
                      (Tree.witness (-49 / 96) true)
                      (Tree.split
                        (Tree.witness (-16) true)
                        (Tree.witness (-95 / 192) true))))
                  (Tree.witness (-97 / 192) true))
                (Tree.witness (-103 / 192) true))
              (Tree.witness (-101 / 192) true))))
        (Tree.witness (-103 / 192) true))
      (Tree.witness (-113 / 192) true)))

private theorem cover0LRRLRRLL : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover0LRRLRRLLTree (by decide +kernel)

private def cover0LRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 5) true)
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.witness (-24) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.split
              (Tree.witness (-64 / 3) true)
              (Tree.witness (-95 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (31 / 64) false))
                      (Tree.witness (-192 / 7) true)))
                  (Tree.split
                    (Tree.witness (-31 / 64) true)
                    (Tree.witness (-64 / 25) false)))
                (Tree.witness (-64 / 3) true))
              (Tree.split
                (Tree.witness (43 / 96) false)
                (Tree.witness (-13 / 24) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32) true)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (-48 / 17) false))
              (Tree.split
                (Tree.witness (83 / 192) false)
                (Tree.split
                  (Tree.witness (-48) true)
                  (Tree.witness (-17 / 32) true))))))
        (Tree.split
          (Tree.witness (-49 / 96) true)
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (-47 / 96) true)))))
      (Tree.split
        (Tree.witness (-64) true)
        (Tree.witness (-35 / 64) true))))

private theorem cover0LRRLRRLR : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover0LRRLRRLRTree (by decide +kernel)


private theorem cover0LRRLRRL : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0LRRLRRLL) (hr.symm ▸ cover0LRRLRRLR)

private def cover0LRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (131 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (119 / 192) false)))
            (Tree.split
              (Tree.witness (67 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 24) true)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (21 / 32) false))))
          (Tree.split
            (Tree.witness (61 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.witness (121 / 192) false))
              (Tree.witness (-101 / 192) true))))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) false)
                    (Tree.split
                      (Tree.witness (33 / 64) false)
                      (Tree.witness (-96 / 7) true)))
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.split
                  (Tree.witness (109 / 192) false)
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (-16) true)
              (Tree.witness (-96 / 35) false)))))
      (Tree.split
        (Tree.witness (5 / 8) false)
        (Tree.split
          (Tree.split
            (Tree.witness (121 / 192) false)
            (Tree.witness (-64 / 23) false))
          (Tree.witness (41 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.witness (125 / 192) false))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (11 / 16) false))
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.witness (-95 / 192) true))
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 8) false)
            (Tree.witness (131 / 192) false))
          (Tree.witness (61 / 96) false))
        (Tree.witness (-192 / 71) false))))

private theorem cover0LRRLRRRLLL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover0LRRLRRRLLLTree (by decide +kernel)

private def cover0LRRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (133 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (131 / 192) false)
              (Tree.witness (-37 / 64) true))
            (Tree.witness (21 / 32) false)))
        (Tree.witness (-192 / 7) true))
      (Tree.witness (65 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 16) true)
        (Tree.split
          (Tree.witness (-96 / 35) false)
          (Tree.split
            (Tree.witness (-64 / 23) false)
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.witness (2 / 3) false)
        (Tree.witness (-192 / 61) false))))

private theorem cover0LRRLRRRLLR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover0LRRLRRRLLRTree (by decide +kernel)


private theorem cover0LRRLRRRLL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0LRRLRRRLLL) (hr.symm ▸ cover0LRRLRRRLLR)

private def cover0LRRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 32) false)
            (Tree.witness (-53 / 96) true))
          (Tree.witness (-13 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.witness (103 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 24) true)
                  (Tree.witness (-24) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 5) true)
                    (Tree.witness (-35 / 64) true))
                  (Tree.split
                    (Tree.witness (-96 / 5) true)
                    (Tree.split
                      (Tree.witness (97 / 192) false)
                      (Tree.witness (-192 / 7) true)))))
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.split
                    (Tree.witness (-192 / 71) false)
                    (Tree.witness (-35 / 64) true))))))
          (Tree.split
            (Tree.witness (91 / 192) false)
            (Tree.witness (-13 / 24) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (113 / 192) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) true)
            (Tree.witness (-109 / 192) true)))
        (Tree.split
          (Tree.witness (7 / 12) false)
          (Tree.witness (49 / 96) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 2) false)
            (Tree.witness (-35 / 64) true))
          (Tree.witness (-103 / 192) true)))
      (Tree.split
        (Tree.witness (-1 / 2) true)
        (Tree.split
          (Tree.split
            (Tree.witness (15 / 32) false)
            (Tree.split
              (Tree.witness (103 / 192) false)
              (Tree.witness (-49 / 96) true)))
          (Tree.witness (91 / 192) false)))))

private theorem cover0LRRLRRRLRL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover0LRRLRRRLRLTree (by decide +kernel)

private def cover0LRRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.witness (-109 / 192) true))
            (Tree.witness (-96) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-35 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (115 / 192) false)
                  (Tree.witness (-192 / 5) true))
                (Tree.witness (7 / 12) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (96) true))
                (Tree.witness (109 / 192) false)))
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (96) true)
                (Tree.witness (37 / 64) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (1 / 12) true))
              (Tree.witness (-19 / 32) true))
            (Tree.witness (-115 / 192) true)))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (109 / 192) false))
              (Tree.witness (-19 / 32) true))
            (Tree.witness (-19 / 32) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover0LRRLRRRLRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover0LRRLRRRLRRTree (by decide +kernel)


private theorem cover0LRRLRRRLR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0LRRLRRRLRL) (hr.symm ▸ cover0LRRLRRRLRR)


private theorem cover0LRRLRRRL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover0LRRLRRRLL) (hr.symm ▸ cover0LRRLRRRLR)

private def cover0LRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) false)
    (Tree.witness (-64 / 21) false))

private theorem cover0LRRLRRRRL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover0LRRLRRRRLTree (by decide +kernel)

private def cover0LRRLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (15 / 32) false))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (89 / 192) false)))
            (Tree.witness (31 / 64) false))
          (Tree.witness (31 / 64) false))
        (Tree.split
          (Tree.witness (-32) true)
          (Tree.witness (-96 / 35) false)))
      (Tree.split
        (Tree.witness (85 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.split
                  (Tree.witness (17 / 192) true)
                  (Tree.witness (-37 / 64) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 12) true)
                  (Tree.witness (-64) true))
                (Tree.witness (13 / 192) true))
              (Tree.split
                (Tree.witness (192) true)
                (Tree.witness (13 / 192) true))))
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.witness (91 / 192) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) false)
      (Tree.split
        (Tree.witness (41 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96) true)
                (Tree.witness (7 / 96) true))
              (Tree.split
                (Tree.witness (-48 / 17) false)
                (Tree.witness (85 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 71) false)
                (Tree.witness (-53 / 96) true))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (79 / 192) false)))
            (Tree.split
              (Tree.witness (11 / 24) false)
              (Tree.witness (-32 / 11) false)))))))

private theorem cover0LRRLRRRRRLLL : Exterior true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover0LRRLRRRRRLLLTree (by decide +kernel)

private def cover0LRRLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 35) false)
                (Tree.split
                  (Tree.witness (3 / 32) true)
                  (Tree.witness (-32) true)))
              (Tree.witness (-48 / 17) false))
            (Tree.split
              (Tree.witness (103 / 192) false)
              (Tree.witness (-32 / 11) false)))
          (Tree.witness (-192 / 67) false)))
      (Tree.witness (91 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (91 / 192) false)
        (Tree.witness (-64 / 23) false))
      (Tree.split
        (Tree.witness (5 / 12) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 12) true)
              (Tree.split
                (Tree.witness (-192 / 67) false)
                (Tree.witness (11 / 192) true)))
            (Tree.witness (13 / 192) true))
          (Tree.witness (83 / 192) false)))))

private theorem cover0LRRLRRRRRLLR : Exterior true true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover0LRRLRRRRRLLRTree (by decide +kernel)


private theorem cover0LRRLRRRRRLL : Exterior true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover0LRRLRRRRRLLL) (hr.symm ▸ cover0LRRLRRRRRLLR)

private def cover0LRRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.witness (91 / 192) false))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.split
          (Tree.witness (77 / 192) false)
          (Tree.witness (-48 / 17) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 71) false)
        (Tree.witness (83 / 192) false))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.witness (5 / 12) false))))

private theorem cover0LRRLRRRRRLR : Exterior true true true (⟨(-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover0LRRLRRRRRLRTree (by decide +kernel)


private theorem cover0LRRLRRRRRL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0LRRLRRRRRLL) (hr.symm ▸ cover0LRRLRRRRRLR)

private def cover0LRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (-37 / 64) true))
            (Tree.witness (192) true)))
        (Tree.witness (96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96) true)
                    (Tree.witness (-37 / 64) true))
                  (Tree.witness (64) true))
                (Tree.witness (1 / 16) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.split
                    (Tree.witness (-96 / 31) false)
                    (Tree.witness (-113 / 192) true)))
                (Tree.split
                  (Tree.witness (49 / 96) false)
                  (Tree.split
                    (Tree.witness (-192 / 61) false)
                    (Tree.witness (5 / 96) true)))))
            (Tree.split
              (Tree.witness (48) true)
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (32) true))))))
        (Tree.split
          (Tree.witness (-64 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 11) false)
                    (Tree.split
                      (Tree.witness (41 / 96) false)
                      (Tree.witness (-37 / 64) true)))
                  (Tree.witness (-64 / 21) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 65) false)
                    (Tree.witness (43 / 96) false))
                  (Tree.witness (-96 / 31) false))))
            (Tree.witness (64) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-3) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-192 / 59) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-3) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (31 / 64) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-16 / 5) false))))

private theorem cover0LRRLRRRRRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover0LRRLRRRRRRTree (by decide +kernel)


private theorem cover0LRRLRRRRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover0LRRLRRRRRL) (hr.symm ▸ cover0LRRLRRRRRR)


private theorem cover0LRRLRRRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover0LRRLRRRRL) (hr.symm ▸ cover0LRRLRRRRR)


private theorem cover0LRRLRRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover0LRRLRRRL) (hr.symm ▸ cover0LRRLRRRR)


private theorem cover0LRRLRR : Exterior true true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover0LRRLRRL) (hr.symm ▸ cover0LRRLRRR)


private theorem cover0LRRLR : Exterior true true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover0LRRLRL) (hr.symm ▸ cover0LRRLRR)

public theorem cover0LRRLR_checked : Exterior true true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := cover0LRRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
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
                    (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-60607241 / 100000000) true)))))
                  (Tree.witness (15679283 / 100000000) false))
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
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLLRTree : Tree :=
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
            (Tree.witness (-17 / 64) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (5 / 32) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))))))
          (Tree.witness (-50000000 / 18699419) true)))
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-13 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-13 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRL_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLRL
private def cover5LLRRRRRRRLRLLLRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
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
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (32 / 7) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-17 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-119 / 192) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (7 / 48) false))))
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-53 / 192) true))
              (Tree.witness (7 / 48) false)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (7 / 48) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-5 / 8) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (29 / 192) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-121 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (29 / 192) false))
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-13 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-5 / 8) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-121 / 192) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-5 / 8) true))))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-53 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-5 / 8) true)))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true))))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.split
                        (Tree.witness (-121 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-119 / 192) true)))))))
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-5 / 8) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRLTree : Tree :=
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
                (Tree.witness (32 / 7) true))))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (32 / 7) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (32 / 7) true))
              (Tree.witness (7 / 48) false)))
          (Tree.witness (32 / 7) true))
        (Tree.witness (7 / 48) false))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-119 / 192) true))))
          (Tree.witness (-121 / 192) true))
        (Tree.witness (-121 / 192) true))
      (Tree.witness (-121 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-5 / 8) true)))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-121 / 192) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (7 / 48) false))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true))))
          (Tree.split
            (Tree.witness (-5 / 8) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (7 / 48) false)))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (7 / 48) false))))
              (Tree.witness (7 / 48) false))))
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (32 / 7) true)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-5 / 8) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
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
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-13 / 48) true))))
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-119 / 192) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-13 / 48) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 8) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-5 / 8) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (81 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (81 / 128), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRR_checked : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLRR
private def cover6RLRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.witness (192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.witness (96 / 61) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192) false)
                      (Tree.witness (-11 / 32) true))
                    (Tree.witness (35 / 192) false))
                  (Tree.witness (-17 / 48) true)))
              (Tree.witness (192) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (48) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48) false)
          (Tree.witness (5 / 24) false))
        (Tree.witness (-96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.witness (-48) false))
                (Tree.witness (32 / 19) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.witness (192) false))
                (Tree.witness (192 / 119) false))
              (Tree.witness (192 / 121) false)))
          (Tree.witness (17 / 96) false))
        (Tree.witness (64) false))))

private theorem cover6RLRLLRLLLL : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover6RLRLLRLLLLTree (by decide +kernel)

private def cover6RLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64) false)
            (Tree.witness (47 / 192) false))
          (Tree.split
            (Tree.witness (192 / 5) false)
            (Tree.witness (41 / 192) false))))
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.witness (192 / 5) false)
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (64) false))))
            (Tree.witness (53 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.split
                (Tree.witness (32) false)
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.witness (-17 / 48) true))))
            (Tree.witness (7 / 32) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 64) false)
        (Tree.witness (192 / 11) false))
      (Tree.split
        (Tree.split
          (Tree.witness (145 / 192) true)
          (Tree.witness (5 / 24) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64) false)
                (Tree.split
                  (Tree.witness (192 / 127) false)
                  (Tree.witness (96) false)))
              (Tree.witness (192 / 7) false))
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 32) false)
                (Tree.witness (192 / 139) false))
              (Tree.witness (47 / 64) true)))
          (Tree.split
            (Tree.witness (24) false)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.witness (16) false)))
              (Tree.split
                (Tree.witness (192 / 11) false)
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.witness (96 / 5) false)))))))))

private theorem cover6RLRLLRLLLR : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover6RLRLLRLLLRTree (by decide +kernel)


private theorem cover6RLRLLRLLL : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6RLRLLRLLLL) (hr.symm ▸ cover6RLRLLRLLLR)

private def cover6RLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (96) false)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (37 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.witness (12) false))
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.split
            (Tree.split
              (Tree.witness (16) false)
              (Tree.witness (35 / 192) false))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover6RLRLLRLLR : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover6RLRLLRLLRTree (by decide +kernel)


private theorem cover6RLRLLRLL : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6RLRLLRLLL) (hr.symm ▸ cover6RLRLLRLLR)

private def cover6RLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.witness (-71 / 192) true))
            (Tree.witness (-25 / 64) true)))
        (Tree.witness (24) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32) false)
          (Tree.split
            (Tree.witness (7 / 96) false)
            (Tree.split
              (Tree.witness (96) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.split
          (Tree.witness (64) false)
          (Tree.split
            (Tree.witness (1 / 16) false)
            (Tree.witness (192 / 5) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 13) false)
          (Tree.witness (-3 / 8) true))
        (Tree.witness (64 / 5) false))))

private theorem cover6RLRLLRLR : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover6RLRLLRLRTree (by decide +kernel)


private theorem cover6RLRLLRL : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6RLRLLRLL) (hr.symm ▸ cover6RLRLLRLR)

private def cover6RLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 119) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 12) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 31) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192) false)
                      (Tree.witness (-37 / 96) true))
                    (Tree.witness (64) false)))
                (Tree.witness (64 / 41) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 121) false)
                  (Tree.witness (192) false))
                (Tree.witness (192 / 121) false))))
          (Tree.witness (7 / 64) false)))
      (Tree.split
        (Tree.witness (192 / 119) false)
        (Tree.split
          (Tree.witness (8 / 5) false)
          (Tree.split
            (Tree.witness (7 / 192) false)
            (Tree.witness (3 / 2) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 115) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (192 / 125) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.witness (192 / 127) false))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (96) false))
                (Tree.witness (3 / 32) false))
              (Tree.split
                (Tree.witness (32) false)
                (Tree.witness (3 / 2) false))))))
      (Tree.split
        (Tree.witness (48 / 29) false)
        (Tree.split
          (Tree.witness (64 / 39) false)
          (Tree.split
            (Tree.witness (5 / 192) false)
            (Tree.witness (64 / 41) false))))))

private theorem cover6RLRLLRRLLL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover6RLRLLRRLLLTree (by decide +kernel)

private def cover6RLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 45) false)
        (Tree.split
          (Tree.witness (64 / 45) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-25 / 64) true))
                (Tree.witness (16 / 11) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 127) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48) false)
                      (Tree.witness (-73 / 192) true))
                    (Tree.witness (96 / 5) false)))
                (Tree.witness (96 / 65) false)))
            (Tree.witness (64 / 47) false))))
      (Tree.witness (192 / 131) false))
    (Tree.split
      (Tree.split
        (Tree.witness (16 / 11) false)
        (Tree.split
          (Tree.witness (16 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 65) false)
                  (Tree.witness (192 / 7) false))
                (Tree.witness (64 / 43) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.witness (32) false))
                (Tree.witness (192 / 127) false)))
            (Tree.witness (32 / 23) false))))
      (Tree.witness (96 / 65) false)))

private theorem cover6RLRLLRRLLR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover6RLRLLRRLLRTree (by decide +kernel)


private theorem cover6RLRLLRRLL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6RLRLLRRLLL) (hr.symm ▸ cover6RLRLLRRLLR)

private def cover6RLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (11 / 96) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (192 / 131) false))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (5 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (1 / 6) false))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (192 / 131) false)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (16 / 11) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (96 / 65) false)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (192 / 131) false)))
              (Tree.witness (32 / 23) false))
            (Tree.witness (7 / 64) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 24) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (96 / 5) false))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (192 / 13) false)
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (4 / 3) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (12) false))
                  (Tree.witness (48 / 35) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 11) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 137) false)))))
          (Tree.split
            (Tree.witness (192 / 139) false)
            (Tree.split
              (Tree.witness (5 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (96 / 73) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (96 / 71) false)))))))))

private theorem cover6RLRLLRRLR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover6RLRLLRRLRTree (by decide +kernel)


private theorem cover6RLRLLRRL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6RLRLLRRLL) (hr.symm ▸ cover6RLRLLRRLR)

private def cover6RLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64) false)
          (Tree.split
            (Tree.witness (1 / 32) false)
            (Tree.witness (192 / 7) false)))
        (Tree.witness (96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 41) false)
                  (Tree.witness (96) false))
                (Tree.witness (48 / 31) false))
              (Tree.witness (64 / 43) false)))
          (Tree.split
            (Tree.witness (1 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.witness (1 / 96) false)))
              (Tree.witness (5 / 192) false))))
        (Tree.witness (192 / 5) false)))
    (Tree.split
      (Tree.witness (96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (96) false)
          (Tree.witness (1 / 64) false))
        (Tree.witness (-1 / 96) false))))

private theorem cover6RLRLLRRRLL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover6RLRLLRRRLLTree (by decide +kernel)

private def cover6RLRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.witness (96 / 67) false)))
            (Tree.witness (-91 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.witness (64 / 3) false))
            (Tree.witness (-7 / 16) true)))
        (Tree.witness (-19 / 48) true))
      (Tree.split
        (Tree.witness (192 / 137) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.split
                (Tree.witness (32) false)
                (Tree.witness (64 / 43) false)))
            (Tree.witness (-9 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.split
                  (Tree.witness (96 / 67) false)
                  (Tree.split
                    (Tree.witness (96 / 67) false)
                    (Tree.witness (96 / 5) false))))
              (Tree.witness (24) false))
            (Tree.witness (-23 / 48) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 7) false)
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (192 / 139) false)))
          (Tree.split
            (Tree.witness (192 / 7) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (48 / 35) false))
              (Tree.split
                (Tree.witness (96 / 5) false)
                (Tree.witness (32 / 23) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (96) false)
            (Tree.witness (-23 / 48) true))
          (Tree.witness (64 / 3) false)))
      (Tree.split
        (Tree.witness (64 / 45) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 5) false)
            (Tree.witness (-1 / 2) true))
          (Tree.split
            (Tree.witness (32) false)
            (Tree.witness (64 / 47) false))))))

private theorem cover6RLRLLRRRLR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover6RLRLLRRRLRTree (by decide +kernel)


private theorem cover6RLRLLRRRL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6RLRLLRRRLL) (hr.symm ▸ cover6RLRLLRRRLR)

private def cover6RLRLLRRRRLTree : Tree :=
  (Tree.witness (7 / 192) false)

private theorem cover6RLRLLRRRRL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover6RLRLLRRRRLTree (by decide +kernel)

private def cover6RLRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 11) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-3 / 8) true))))
          (Tree.witness (-41 / 96) true))
        (Tree.witness (-25 / 64) true))
      (Tree.witness (-19 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.witness (-37 / 96) true))
                (Tree.witness (-19 / 48) true))
              (Tree.split
                (Tree.witness (32 / 23) false)
                (Tree.split
                  (Tree.witness (64 / 45) false)
                  (Tree.witness (1 / 64) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.witness (5 / 192) false))
                (Tree.split
                  (Tree.witness (192 / 11) false)
                  (Tree.witness (1 / 96) false)))
              (Tree.split
                (Tree.witness (192 / 137) false)
                (Tree.split
                  (Tree.witness (96 / 67) false)
                  (Tree.witness (0) false)))))
          (Tree.split
            (Tree.witness (32 / 25) false)
            (Tree.witness (48 / 37) false)))
        (Tree.split
          (Tree.witness (1 / 96) false)
          (Tree.split
            (Tree.witness (-5 / 12) true)
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.witness (-13 / 32) true))
                (Tree.split
                  (Tree.witness (96 / 73) false)
                  (Tree.witness (-41 / 96) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 192) false)
                    (Tree.witness (-27 / 64) true))
                  (Tree.witness (1 / 192) false))
                (Tree.split
                  (Tree.witness (192 / 13) false)
                  (Tree.witness (-1 / 192) false))))
            (Tree.split
              (Tree.witness (96 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 11) false)
                  (Tree.witness (-1 / 64) false))
                (Tree.witness (192 / 11) false))))
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.witness (48 / 37) false))))
        (Tree.split
          (Tree.witness (-1 / 96) false)
          (Tree.witness (-41 / 96) true)))))

private theorem cover6RLRLLRRRRRL : Exterior false false true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover6RLRLLRRRRRLTree (by decide +kernel)

private def cover6RLRLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 35) false)
                  (Tree.witness (192 / 19) false))
                (Tree.witness (-5 / 12) true)))
            (Tree.witness (12) false)))
        (Tree.split
          (Tree.witness (1 / 48) false)
          (Tree.split
            (Tree.witness (-13 / 32) true)
            (Tree.witness (64 / 7) false))))
      (Tree.witness (12) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 133) false)
                  (Tree.witness (1 / 64) false))
                (Tree.witness (192 / 11) false))
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.witness (1 / 48) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 11) false)
                  (Tree.witness (1 / 96) false))
                (Tree.witness (96 / 5) false))
              (Tree.witness (192 / 139) false)))
          (Tree.witness (192 / 145) false))
        (Tree.split
          (Tree.witness (-1 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.witness (-77 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 35) false)
                  (Tree.witness (1 / 96) false))
                (Tree.split
                  (Tree.witness (4 / 3) false)
                  (Tree.witness (-1 / 192) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.split
                  (Tree.witness (32 / 3) false)
                  (Tree.witness (-19 / 48) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.witness (1 / 96) false))
                (Tree.split
                  (Tree.witness (96 / 71) false)
                  (Tree.witness (-1 / 96) false)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 7) false)
              (Tree.witness (96 / 73) false))
            (Tree.witness (12) false)))
        (Tree.split
          (Tree.witness (-5 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 48) false)
                    (Tree.witness (64 / 49) false))
                  (Tree.witness (-13 / 32) true))
                (Tree.witness (64 / 7) false)))
            (Tree.split
              (Tree.witness (32 / 3) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 3) false)
                  (Tree.witness (-1 / 48) false))
                (Tree.witness (32 / 3) false))))))))

private theorem cover6RLRLLRRRRRR : Exterior false false true (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover6RLRLLRRRRRRTree (by decide +kernel)


private theorem cover6RLRLLRRRRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover6RLRLLRRRRRL) (hr.symm ▸ cover6RLRLLRRRRRR)


private theorem cover6RLRLLRRRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6RLRLLRRRRL) (hr.symm ▸ cover6RLRLLRRRRR)


private theorem cover6RLRLLRRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6RLRLLRRRL) (hr.symm ▸ cover6RLRLLRRRR)


private theorem cover6RLRLLRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6RLRLLRRL) (hr.symm ▸ cover6RLRLLRRR)


private theorem cover6RLRLLR : Exterior false false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6RLRLLRL) (hr.symm ▸ cover6RLRLLRR)

public theorem cover6RLRLLR_checked : Exterior false false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover6RLRLLR

end CFM.Six.PhaseCover
