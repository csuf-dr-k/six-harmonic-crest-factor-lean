module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0LRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (7 / 12) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 31) true)
                  (Tree.witness (13 / 64) true))
                (Tree.witness (7 / 12) false))
              (Tree.witness (-64 / 9) true)))
          (Tree.witness (-64 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 8) false)
              (Tree.witness (-8) true))
            (Tree.split
              (Tree.witness (35 / 192) true)
              (Tree.split
                (Tree.witness (17 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 25) true)
                      (Tree.witness (1 / 6) true))
                    (Tree.witness (-192 / 23) true))
                  (Tree.witness (15679283 / 100000000) true)))))
          (Tree.split
            (Tree.witness (-12) true)
            (Tree.split
              (Tree.witness (53 / 96) false)
              (Tree.witness (-192 / 19) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 25) true)
                (Tree.witness (7 / 12) false))
              (Tree.witness (-64 / 9) true))
            (Tree.split
              (Tree.witness (9 / 16) false)
              (Tree.witness (-41 / 96) true)))
          (Tree.split
            (Tree.witness (-192 / 23) true)
            (Tree.split
              (Tree.witness (101 / 192) false)
              (Tree.witness (-96 / 11) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 12) false)
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.split
                  (Tree.witness (-96 / 11) true)
                  (Tree.split
                    (Tree.witness (61 / 96) false)
                    (Tree.witness (-192 / 19) true)))))
            (Tree.split
              (Tree.witness (35 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-83 / 192) true)
                    (Tree.witness (-192 / 19) true))
                  (Tree.witness (39 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-15 / 32) true)
                    (Tree.split
                      (Tree.witness (-48 / 5) true)
                      (Tree.witness (-85 / 192) true)))
                  (Tree.witness (7 / 12) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (107 / 192) false)
              (Tree.witness (-64 / 7) true))
            (Tree.split
              (Tree.witness (25 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 7) true)
                      (Tree.witness (15679283 / 100000000) true))
                    (Tree.witness (-192 / 17) true)))
                (Tree.split
                  (Tree.witness (-192 / 17) true)
                  (Tree.witness (13 / 24) false)))))))))

private theorem cover0LRRLLLLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover0LRRLLLLLLTree (by decide +kernel)

private def cover0LRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (13 / 24) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (107 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (31 / 192) true))
                (Tree.witness (-85 / 192) true)))
            (Tree.split
              (Tree.witness (35 / 192) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.witness (-95 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 48) false)
              (Tree.witness (-192 / 19) true))
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) true)
                    (Tree.witness (97 / 192) false))
                  (Tree.witness (15679283 / 100000000) true))
                (Tree.witness (1 / 2) false)))))
        (Tree.split
          (Tree.witness (31 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 96) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-48 / 5) true)
                      (Tree.witness (15679283 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) true))))
            (Tree.witness (15679283 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (101 / 192) false)
              (Tree.witness (-23 / 48) true))
            (Tree.split
              (Tree.witness (95 / 192) false)
              (Tree.witness (-25 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-83 / 192) true)
                  (Tree.witness (13 / 24) false))
                (Tree.witness (49 / 96) false)))
            (Tree.witness (91 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) true)
              (Tree.split
                (Tree.witness (1 / 6) true)
                (Tree.witness (107 / 192) false)))
            (Tree.witness (1 / 6) true))
          (Tree.witness (101 / 192) false)))))

private theorem cover0LRRLLLLLR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover0LRRLLLLLRTree (by decide +kernel)


private theorem cover0LRRLLLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0LRRLLLLLL) (hr.symm ▸ cover0LRRLLLLLR)

private def cover0LRRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 3) true)
          (Tree.witness (35 / 64) false))
        (Tree.witness (-192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (9 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 13) true)
                (Tree.witness (9 / 16) false))
              (Tree.witness (107 / 192) false)))
          (Tree.witness (13 / 24) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 33) false)
              (Tree.witness (37 / 64) false))
            (Tree.split
              (Tree.witness (192) true)
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.split
                  (Tree.witness (107 / 192) false)
                  (Tree.witness (192) true)))))
          (Tree.split
            (Tree.witness (107 / 192) false)
            (Tree.split
              (Tree.witness (48 / 25) false)
              (Tree.witness (35 / 64) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (53 / 96) false)
        (Tree.split
          (Tree.witness (-96) true)
          (Tree.witness (13 / 24) false)))
      (Tree.split
        (Tree.witness (13 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.witness (107 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.witness (53 / 96) false))
              (Tree.witness (53 / 96) false)))
          (Tree.witness (17 / 32) false)))))

private theorem cover0LRRLLLLRLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover0LRRLLLLRLLTree (by decide +kernel)

private def cover0LRRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-12) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 7) true)
                (Tree.split
                  (Tree.witness (3 / 16) true)
                  (Tree.split
                    (Tree.witness (-192 / 13) true)
                    (Tree.witness (101 / 192) false))))
              (Tree.split
                (Tree.witness (-192 / 11) true)
                (Tree.witness (17 / 32) false)))
            (Tree.witness (-192 / 17) true)))
        (Tree.split
          (Tree.witness (-16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192) true)
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 3) true)
                    (Tree.witness (33 / 64) false))
                  (Tree.witness (192) true))))
            (Tree.witness (-96 / 7) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.witness (1 / 2) false))
            (Tree.witness (-48 / 5) true)))
        (Tree.witness (-192 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 11) false)
          (Tree.split
            (Tree.witness (25 / 48) false)
            (Tree.witness (-192 / 11) true)))
        (Tree.split
          (Tree.witness (-24 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.witness (35 / 64) false))
              (Tree.witness (101 / 192) false))
            (Tree.witness (-64 / 3) true))))))

private theorem cover0LRRLLLLRLR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover0LRRLLLLRLRTree (by decide +kernel)


private theorem cover0LRRLLLLRL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0LRRLLLLRLL) (hr.symm ▸ cover0LRRLLLLRLR)

private def cover0LRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (13 / 24) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (33 / 64) false)
              (Tree.witness (-192 / 17) true))
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.split
                (Tree.witness (12 / 7) false)
                (Tree.witness (15 / 32) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (2) false)
              (Tree.witness (-96 / 7) true))
            (Tree.witness (32 / 17) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (97 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 7) true)
                  (Tree.witness (15679283 / 100000000) true))
                (Tree.split
                  (Tree.witness (-192 / 11) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-16) true)
                      (Tree.witness (15679283 / 100000000) true))))))
            (Tree.witness (95 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 19) false)
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.split
                  (Tree.witness (-64 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 11) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) true)
                        (Tree.witness (7 / 48) true)))
                    (Tree.witness (192) true)))))
            (Tree.witness (48 / 29) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 48) false)
              (Tree.split
                (Tree.witness (-96 / 7) true)
                (Tree.witness (23 / 48) false)))
            (Tree.witness (11 / 24) false))
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.witness (-192 / 7) true))
            (Tree.witness (29 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (97 / 192) false)
                    (Tree.witness (-192 / 7) true))
                  (Tree.witness (1 / 2) false))
                (Tree.witness (23 / 48) false)))
            (Tree.witness (11 / 24) false))
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 5) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-24) true)
                      (Tree.witness (15 / 32) false))
                    (Tree.split
                      (Tree.witness (-192 / 7) true)
                      (Tree.witness (91 / 192) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 64) false)
                    (Tree.witness (192) true))
                  (Tree.witness (47 / 96) false))))
            (Tree.witness (11 / 24) false))))))

private theorem cover0LRRLLLLRR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover0LRRLLLLRRTree (by decide +kernel)


private theorem cover0LRRLLLLR : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0LRRLLLLRL) (hr.symm ▸ cover0LRRLLLLRR)


private theorem cover0LRRLLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0LRRLLLLL) (hr.symm ▸ cover0LRRLLLLR)

private def cover0LRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (53 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (107 / 192) false)
                (Tree.witness (-192 / 19) true))
              (Tree.witness (31 / 192) true)))
          (Tree.witness (31 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (59 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 5) true)
                    (Tree.witness (55 / 96) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (109 / 192) false)
                      (Tree.witness (-64 / 29) false))
                    (Tree.witness (13 / 24) false))))
              (Tree.witness (13 / 24) false)))
          (Tree.witness (9 / 16) false))))
    (Tree.split
      (Tree.witness (25 / 48) false)
      (Tree.witness (1 / 6) true)))

private theorem cover0LRRLLLRL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover0LRRLLLRLTree (by decide +kernel)

private def cover0LRRLLLRRLLTree : Tree :=
  (Tree.witness (55 / 96) false)

private theorem cover0LRRLLLRRLL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover0LRRLLLRRLLTree (by decide +kernel)

private def cover0LRRLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 11) true)
              (Tree.witness (107 / 192) false))
            (Tree.witness (109 / 192) false))
          (Tree.witness (-192 / 17) true))
        (Tree.split
          (Tree.witness (17 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.witness (15679283 / 100000000) true))
            (Tree.split
              (Tree.witness (-192 / 13) true)
              (Tree.witness (15679283 / 100000000) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.witness (-12 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-12 / 11) true)
                  (Tree.witness (107 / 192) false))
                (Tree.witness (-192 / 173) true))
              (Tree.witness (-12 / 11) true)))
          (Tree.witness (-96 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 24) false)
                    (Tree.witness (-96 / 5) true))
                  (Tree.witness (103 / 192) false)))
              (Tree.witness (103 / 192) false))
            (Tree.witness (13 / 24) false))
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-16) true)
                  (Tree.witness (15679283 / 100000000) true))
                (Tree.witness (-64) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-12) true)
              (Tree.witness (15679283 / 100000000) true))
            (Tree.split
              (Tree.witness (-192 / 13) true)
              (Tree.witness (109 / 192) false))))
        (Tree.witness (15679283 / 100000000) true))
      (Tree.split
        (Tree.witness (-192 / 167) true)
        (Tree.split
          (Tree.witness (49 / 96) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (15679283 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) true)))))))

private theorem cover0LRRLLLRRLRL : Exterior true true true (⟨(-1), (-3 / 4), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-3 / 4), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover0LRRLLLRRLRLTree (by decide +kernel)

private def cover0LRRLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (103 / 192) false)
          (Tree.witness (-16 / 7) false))
        (Tree.split
          (Tree.witness (1 / 2) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.witness (101 / 192) false))
            (Tree.witness (17 / 32) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 85) false)
              (Tree.witness (13 / 24) false))
            (Tree.witness (53 / 96) false))
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.split
          (Tree.witness (33 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 83) false)
                  (Tree.witness (97 / 192) false))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.split
                    (Tree.witness (47 / 96) false)
                    (Tree.witness (-50000000 / 18699419) false)))))
            (Tree.witness (-64 / 27) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 2) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 64) false)
                (Tree.witness (-16 / 7) false))
              (Tree.witness (101 / 192) false))
            (Tree.witness (17 / 32) false)))
        (Tree.witness (1 / 2) false))
      (Tree.split
        (Tree.witness (-192 / 167) true)
        (Tree.witness (103 / 192) false))))

private theorem cover0LRRLLLRRLRR : Exterior true true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover0LRRLLLRRLRRTree (by decide +kernel)


private theorem cover0LRRLLLRRLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover0LRRLLLRRLRL) (hr.symm ▸ cover0LRRLLLRRLRR)


private theorem cover0LRRLLLRRL : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0LRRLLLRRLL) (hr.symm ▸ cover0LRRLLLRRLR)

private def cover0LRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (33 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 2) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-64) true)
                      (Tree.witness (15679283 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) true))))
            (Tree.witness (15679283 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) true))
      (Tree.witness (49 / 96) false)))

private theorem cover0LRRLLLRRR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover0LRRLLLRRRTree (by decide +kernel)


private theorem cover0LRRLLLRR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0LRRLLLRRL) (hr.symm ▸ cover0LRRLLLRRR)


private theorem cover0LRRLLLR : Exterior true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0LRRLLLRL) (hr.symm ▸ cover0LRRLLLRR)


private theorem cover0LRRLLL : Exterior true true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0LRRLLLL) (hr.symm ▸ cover0LRRLLLR)

private def cover0LRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (109 / 192) false)
                  (Tree.witness (-29 / 64) true))
                (Tree.witness (-41 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 32) false)
                  (Tree.witness (-64 / 29) false))
                (Tree.split
                  (Tree.witness (1 / 2) false)
                  (Tree.witness (-5 / 12) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (53 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-11 / 24) true)
                        (Tree.witness (-192 / 85) false))
                      (Tree.witness (59 / 96) false))
                    (Tree.split
                      (Tree.witness (-43 / 96) true)
                      (Tree.witness (115 / 192) false))))
                (Tree.witness (29 / 48) false))
              (Tree.split
                (Tree.witness (-192 / 89) false)
                (Tree.witness (13 / 24) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.witness (-79 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 64) false)
                  (Tree.witness (-41 / 96) true))
                (Tree.split
                  (Tree.witness (49 / 96) false)
                  (Tree.witness (-31 / 64) true)))
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.witness (33 / 64) false))))))
      (Tree.split
        (Tree.witness (33 / 64) false)
        (Tree.split
          (Tree.witness (109 / 192) false)
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.witness (49 / 96) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (53 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 31) false)
                (Tree.split
                  (Tree.witness (31 / 64) false)
                  (Tree.witness (-192 / 11) true)))
              (Tree.split
                (Tree.witness (-192 / 91) false)
                (Tree.split
                  (Tree.witness (1 / 2) false)
                  (Tree.witness (-192 / 85) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 23) false)
                (Tree.split
                  (Tree.witness (31 / 64) false)
                  (Tree.witness (-64 / 29) false)))
              (Tree.witness (-96 / 43) false)))
          (Tree.witness (-192 / 89) false)))
      (Tree.split
        (Tree.witness (95 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (89 / 192) false)
            (Tree.witness (89 / 192) false))
          (Tree.witness (29 / 64) false)))))

private theorem cover0LRRLLRL : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover0LRRLLRLTree (by decide +kernel)

private def cover0LRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (101 / 192) false)
        (Tree.split
          (Tree.witness (37 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (115 / 192) false)
              (Tree.witness (103 / 192) false))
            (Tree.witness (17 / 32) false))))
      (Tree.witness (49 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.witness (25 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 89) false)
                (Tree.witness (95 / 192) false))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (23 / 48) false)
                  (Tree.witness (-50000000 / 18699419) false))))
            (Tree.split
              (Tree.witness (97 / 192) false)
              (Tree.split
                (Tree.witness (-96 / 85) true)
                (Tree.witness (91 / 192) false))))
          (Tree.split
            (Tree.witness (-64 / 29) false)
            (Tree.witness (31 / 64) false))))
      (Tree.witness (31 / 64) false)))

private theorem cover0LRRLLRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover0LRRLLRRTree (by decide +kernel)


private theorem cover0LRRLLR : Exterior true true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0LRRLLRL) (hr.symm ▸ cover0LRRLLRR)


private theorem cover0LRRLL : Exterior true true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0LRRLLL) (hr.symm ▸ cover0LRRLLR)

public theorem cover0LRRLL_checked : Exterior true true true (⟨(-1), (0), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover0LRRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLLTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true))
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
                                (Tree.split
                                  (Tree.witness (-50000000 / 18699419) true)
                                  (Tree.witness (25000000 / 5300587) true))
                                (Tree.witness (-60607241 / 100000000) true))
                              (Tree.witness (25000000 / 5300587) true))))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.split
                              (Tree.witness (-50000000 / 18699419) true)
                              (Tree.witness (25000000 / 5300587) true)))
                          (Tree.witness (-50000000 / 18699419) true))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-17 / 64) true)
                          (Tree.witness (-50000000 / 18699419) true))
                        (Tree.witness (25000000 / 5300587) true))))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLLTree : Tree :=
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
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRLTree : Tree :=
  (Tree.split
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
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-29 / 48) true))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLLRTree : Tree :=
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
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (131 / 256), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (131 / 256), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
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
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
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
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (-60607241 / 100000000) true))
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
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-29 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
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
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-29 / 48) true))))))
      (Tree.split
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
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-13 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-13 / 48) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-29 / 48) true)
                    (Tree.witness (-50000000 / 18699419) true))))
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.witness (-96 / 73) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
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
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-13 / 48) true)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRLTree : Tree :=
  (Tree.witness (-9 / 32) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-64 / 49) false)))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-55 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-9 / 32) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-9 / 32) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-64 / 49) false)))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (32 / 7) true))
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.witness (-121 / 192) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.witness (-5 / 8) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-9 / 32) true))
                  (Tree.witness (-96 / 73) false)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-9 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-55 / 192) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-9 / 32) true))
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (-119 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true)))
          (Tree.witness (-55 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.split
                          (Tree.witness (-53 / 192) true)
                          (Tree.witness (-121 / 192) true))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-13 / 48) true))
                (Tree.witness (-96 / 73) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-64 / 49) false))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (-13 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-121 / 192) true))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-53 / 192) true)))))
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
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-121 / 192) true))))
      (Tree.witness (-1638027 / 6250000) true))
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
                      (Tree.witness (-121 / 192) true)))
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-121 / 192) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-5 / 8) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-1638027 / 6250000) true)))))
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
            (Tree.witness (-5 / 8) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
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
                        (Tree.witness (-96 / 73) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-96 / 73) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (-13 / 48) true)
                              (Tree.witness (-96 / 73) false)))
                          (Tree.split
                            (Tree.witness (-13 / 48) true)
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.split
                                    (Tree.split
                                      (Tree.witness (-1638027 / 6250000) true)
                                      (Tree.witness (-61 / 96) true))
                                    (Tree.witness (-61 / 96) true))
                                  (Tree.witness (-1638027 / 6250000) true))
                                (Tree.split
                                  (Tree.witness (9 / 64) false)
                                  (Tree.witness (-1638027 / 6250000) true)))
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-61 / 96) true)
                                  (Tree.witness (-53 / 192) true))
                                (Tree.split
                                  (Tree.witness (-61 / 96) true)
                                  (Tree.witness (-1638027 / 6250000) true))))))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (-64 / 49) false)))
                          (Tree.witness (7 / 48) false))
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-17 / 64) true)))))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLRLL
private def cover6RRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 48) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (21 / 64) false)))
              (Tree.witness (24 / 17) false))
            (Tree.split
              (Tree.witness (-15 / 16) true)
              (Tree.witness (96 / 67) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-181 / 192) true)
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-192 / 91) false)
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 119) false)
          (Tree.witness (192 / 121) false))
        (Tree.witness (64 / 43) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (192 / 137) false))
                (Tree.witness (-192 / 89) false))
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (64 / 43) false))
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))
                  (Tree.split
                    (Tree.witness (192 / 137) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 133) false)
                          (Tree.witness (-32 / 31) true))
                        (Tree.witness (192 / 137) false))
                      (Tree.witness (32 / 23) false))))))
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (32 / 23) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (192 / 139) false))
                      (Tree.witness (-1) true))
                    (Tree.witness (-192 / 191) true)))))
            (Tree.witness (-96 / 95) true))))))

private theorem cover6RRLLLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover6RRLLLLLTree (by decide +kernel)

private def cover6RRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.witness (-16 / 15) true))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true)))))

private theorem cover6RRLLLLR : Exterior false false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover6RRLLLLRTree (by decide +kernel)


private theorem cover6RRLLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6RRLLLLL) (hr.symm ▸ cover6RRLLLLR)

private def cover6RRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (3 / 2) false)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))))
    (Tree.witness (-1) true))

private theorem cover6RRLLLR : Exterior false false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover6RRLLLRTree (by decide +kernel)


private theorem cover6RRLLL : Exterior false false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6RRLLLL) (hr.symm ▸ cover6RRLLLR)

private def cover6RRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 16) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 96) false)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (9 / 32) false)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.split
            (Tree.witness (-175 / 192) true)
            (Tree.split
              (Tree.witness (61 / 192) false)
              (Tree.witness (-50000000 / 18699419) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 12) true)
            (Tree.split
              (Tree.witness (53 / 192) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (47 / 192) false))))
          (Tree.witness (-191 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (47 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 32) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (-91 / 96) true)))
            (Tree.witness (25 / 96) false)))
        (Tree.split
          (Tree.witness (43 / 192) false)
          (Tree.witness (-91 / 96) true)))))

private theorem cover6RRLLRLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover6RRLLRLLLTree (by decide +kernel)

private def cover6RRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (19 / 64) false)
        (Tree.split
          (Tree.witness (25 / 96) false)
          (Tree.witness (96 / 73) false)))
      (Tree.witness (23 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (49 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 83) false)
                  (Tree.split
                    (Tree.witness (1 / 4) false)
                    (Tree.witness (-50000000 / 18699419) false)))
                (Tree.witness (15 / 64) false)))
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.split
                (Tree.witness (192 / 151) false)
                (Tree.witness (5 / 24) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (59 / 192) false)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.witness (32 / 25) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 96) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (-192 / 191) true))
                (Tree.witness (5 / 24) false)))
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 96) false)
                    (Tree.witness (48 / 37) false))
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.witness (32 / 25) false)))
                (Tree.witness (35 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (4 / 3) false)
                (Tree.witness (15 / 64) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-1) true))))
            (Tree.witness (192 / 155) false))))
      (Tree.witness (11 / 48) false)))

private theorem cover6RRLLRLLR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover6RRLLRLLRTree (by decide +kernel)


private theorem cover6RRLLRLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6RRLLRLLL) (hr.symm ▸ cover6RRLLRLLR)

private def cover6RRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (21 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 24) true)
              (Tree.split
                (Tree.witness (-43 / 48) true)
                (Tree.witness (-23 / 24) true)))
            (Tree.split
              (Tree.witness (-95 / 96) true)
              (Tree.split
                (Tree.witness (-173 / 192) true)
                (Tree.witness (-1) true))))
          (Tree.witness (-1) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 25) false)
          (Tree.split
            (Tree.witness (32 / 25) false)
            (Tree.split
              (Tree.witness (7 / 24) false)
              (Tree.witness (4 / 3) false))))
        (Tree.witness (1 / 4) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 151) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (192 / 151) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 155) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (96 / 77) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 48) true)
              (Tree.witness (192 / 155) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (96 / 79) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (49 / 192) false)
            (Tree.split
              (Tree.witness (17 / 64) false)
              (Tree.witness (48 / 41) false)))
          (Tree.witness (47 / 192) false)))))

private theorem cover6RRLLRLR : Exterior false false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover6RRLLRLRTree (by decide +kernel)


private theorem cover6RRLLRL : Exterior false false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6RRLLRLL) (hr.symm ▸ cover6RRLLRLR)

private def cover6RRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (59 / 192) false)
            (Tree.witness (-175 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 48) true)
              (Tree.split
                (Tree.witness (59 / 192) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-27 / 32) true))))
            (Tree.witness (-91 / 96) true)))
        (Tree.witness (-79 / 96) true))
      (Tree.split
        (Tree.witness (-89 / 96) true)
        (Tree.witness (-175 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (9 / 32) false)
            (Tree.witness (64 / 49) false))
          (Tree.split
            (Tree.witness (131 / 192) true)
            (Tree.witness (4 / 3) false)))
        (Tree.witness (1 / 4) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 32) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (43 / 192) false)))
              (Tree.split
                (Tree.witness (96 / 77) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (37 / 192) false)
                      (Tree.witness (-192 / 185) true))
                    (Tree.witness (-48 / 43) true))
                  (Tree.witness (35 / 192) false))))
            (Tree.split
              (Tree.witness (-63 / 64) true)
              (Tree.witness (96 / 79) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (11 / 48) false))
                (Tree.witness (-192 / 185) true))
              (Tree.split
                (Tree.witness (2 / 3) true)
                (Tree.split
                  (Tree.witness (-16 / 15) true)
                  (Tree.witness (41 / 192) false))))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (16 / 13) false))))
        (Tree.split
          (Tree.witness (7 / 32) false)
          (Tree.split
            (Tree.witness (19 / 96) false)
            (Tree.split
              (Tree.witness (-31 / 32) true)
              (Tree.witness (5 / 24) false)))))))

private theorem cover6RRLLRRL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover6RRLLRRLTree (by decide +kernel)

private def cover6RRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (-23 / 24) true))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 16) false)
                (Tree.witness (-1) true))
              (Tree.witness (48 / 35) false))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 16) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (4 / 3) false)))
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.witness (53 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (16 / 13) false))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (43 / 192) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (192 / 173) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (32 / 29) false)))))))

private theorem cover6RRLLRRR : Exterior false false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover6RRLLRRRTree (by decide +kernel)


private theorem cover6RRLLRR : Exterior false false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6RRLLRRL) (hr.symm ▸ cover6RRLLRRR)


private theorem cover6RRLLR : Exterior false false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6RRLLRL) (hr.symm ▸ cover6RRLLRR)


private theorem cover6RRLL : Exterior false false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6RRLLL) (hr.symm ▸ cover6RRLLR)

private def cover6RRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 187) true)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-50000000 / 18699419) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 187) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 15) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 185) true)
                      (Tree.split
                        (Tree.witness (-64 / 29) false)
                        (Tree.witness (-12 / 11) true)))
                    (Tree.witness (-192 / 167) true)))
                (Tree.witness (-192 / 181) true))
              (Tree.witness (-192 / 181) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (-24 / 23) true))
              (Tree.witness (-24 / 23) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (-37 / 96) true))
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (-50000000 / 38852541) true)))))
      (Tree.witness (-96 / 89) true))
    (Tree.witness (-96 / 89) true))

private theorem cover6RRLRL : Exterior false false true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover6RRLRLTree (by decide +kernel)

private def cover6RRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 96) false)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.witness (-50000000 / 18699419) false))))
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (37 / 192) false))
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.witness (-50000000 / 18699419) false))))
    (Tree.witness (-50000000 / 18699419) false))

private theorem cover6RRLRRLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover6RRLRRLLLTree (by decide +kernel)

private def cover6RRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 79) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.split
                        (Tree.witness (64 / 51) false)
                        (Tree.witness (-50000000 / 18699419) false)))
                    (Tree.witness (-50000000 / 18699419) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 32) false)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.split
                    (Tree.witness (37 / 192) false)
                    (Tree.witness (-50000000 / 18699419) false))))
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.split
                        (Tree.witness (13 / 64) false)
                        (Tree.witness (-8 / 7) true)))
                    (Tree.witness (-64 / 59) true))
                  (Tree.witness (-192 / 175) true))
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) false)
                      (Tree.witness (35 / 192) false)))))
              (Tree.witness (-192 / 71) false)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-64 / 23) false))
              (Tree.witness (-50000000 / 18699419) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.witness (-50000000 / 18699419) false))
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.split
                (Tree.witness (-192 / 71) false)
                (Tree.witness (3 / 16) false))))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 35) false)
                (Tree.witness (19 / 96) false))
              (Tree.witness (-50000000 / 18699419) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-96 / 35) false))
            (Tree.witness (7 / 32) false))
          (Tree.split
            (Tree.witness (-64 / 23) false)
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.witness (-64 / 23) false))))))
    (Tree.witness (-192 / 67) false))

private theorem cover6RRLRRLLR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover6RRLRRLLRTree (by decide +kernel)


private theorem cover6RRLRRLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6RRLRRLLL) (hr.symm ▸ cover6RRLRRLLR)

private def cover6RRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) false)
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (-64 / 21) false))
      (Tree.witness (-192 / 71) false)))

private theorem cover6RRLRRLR : Exterior false false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover6RRLRRLRTree (by decide +kernel)


private theorem cover6RRLRRL : Exterior false false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6RRLRRLL) (hr.symm ▸ cover6RRLRRLR)

private def cover6RRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 187) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-32) true)
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (-50000000 / 18699419) false)))
                    (Tree.witness (-50000000 / 18699419) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 63) true)
                (Tree.witness (19 / 96) false))
              (Tree.witness (-192 / 67) false)))
          (Tree.witness (-1) true))
        (Tree.witness (-192 / 179) true)))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) false)
      (Tree.split
        (Tree.witness (-192 / 71) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 18699419) false)))))

private theorem cover6RRLRRRLL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover6RRLRRRLLTree (by decide +kernel)

private def cover6RRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 89) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (-50000000 / 38852541) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) true)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.split
            (Tree.witness (-192 / 181) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 91) true)
                (Tree.witness (1 / 6) false))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (3 / 16) false))
              (Tree.witness (-50000000 / 38852541) true))))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.witness (-192 / 59) false)
        (Tree.witness (-50000000 / 38852541) true))))

private theorem cover6RRLRRRLR : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover6RRLRRRLRTree (by decide +kernel)


private theorem cover6RRLRRRL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6RRLRRRLL) (hr.symm ▸ cover6RRLRRRLR)

private def cover6RRLRRRRTree : Tree :=
  (Tree.witness (-192 / 167) true)

private theorem cover6RRLRRRR : Exterior false false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover6RRLRRRRTree (by decide +kernel)


private theorem cover6RRLRRR : Exterior false false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6RRLRRRL) (hr.symm ▸ cover6RRLRRRR)


private theorem cover6RRLRR : Exterior false false true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6RRLRRL) (hr.symm ▸ cover6RRLRRR)


private theorem cover6RRLR : Exterior false false true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6RRLRL) (hr.symm ▸ cover6RRLRR)


private theorem cover6RRL : Exterior false false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover6RRLL) (hr.symm ▸ cover6RRLR)

public theorem cover6RRL_checked : Exterior false false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover6RRL

end CFM.Six.PhaseCover
