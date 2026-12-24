module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4LLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.witness (-23 / 64) true))
        (Tree.split
          (Tree.witness (25 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 96) false)
              (Tree.split
                (Tree.witness (7 / 16) false)
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (5 / 12) false))))
            (Tree.witness (83 / 192) false))))
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (2) false)
            (Tree.witness (-1 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (5 / 12) false))
                (Tree.witness (-25 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.witness (192 / 97) false))
                (Tree.witness (-77 / 192) true)))
            (Tree.witness (-3 / 8) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 29) false)
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.witness (64 / 33) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 5) true)
                (Tree.witness (-3 / 8) true))
              (Tree.witness (-64 / 3) true))
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.split
                (Tree.witness (-96 / 5) true)
                (Tree.witness (-71 / 192) true)))))
        (Tree.split
          (Tree.witness (96 / 43) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (47 / 96) false)
                    (Tree.witness (-192 / 19) true))
                  (Tree.witness (7 / 16) false))
                (Tree.witness (48 / 23) false))
              (Tree.witness (192 / 95) false))
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 64) false)
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.witness (83 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 31) false)
                    (Tree.witness (-192 / 11) true))
                  (Tree.witness (43 / 96) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 23) false)
                    (Tree.witness (-5 / 12) true))
                  (Tree.witness (192 / 95) false)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.witness (-71 / 192) true))
        (Tree.split
          (Tree.witness (96 / 47) false)
          (Tree.split
            (Tree.witness (96 / 53) false)
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (192 / 109) false)))))))

private theorem cover4LLLLLL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover4LLLLLLTree (by decide +kernel)

private def cover4LLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.witness (29 / 64) false))
      (Tree.witness (-23 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (17 / 32) false))
                (Tree.witness (-23 / 64) true)))
            (Tree.witness (-35 / 96) true))
          (Tree.witness (-25 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 91) false)
            (Tree.witness (25 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.split
                (Tree.witness (11 / 24) false)
                (Tree.split
                  (Tree.witness (-27 / 64) true)
                  (Tree.witness (7 / 16) false))))
            (Tree.witness (-7 / 16) true))))
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 17) false)
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (24 / 13) false)))
          (Tree.witness (-13 / 32) true)))))

private theorem cover4LLLLLR : Exterior false true true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover4LLLLLRTree (by decide +kernel)


private theorem cover4LLLLL : Exterior false true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover4LLLLLL) (hr.symm ▸ cover4LLLLLR)

private def cover4LLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.split
              (Tree.witness (-192 / 19) true)
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (-64 / 5) true))))
          (Tree.witness (-192 / 17) true)))
      (Tree.witness (-16) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (73 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 8) false)
                (Tree.witness (-16) true))
              (Tree.witness (67 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 19) true)
              (Tree.witness (71 / 192) false))
            (Tree.split
              (Tree.witness (-16) true)
              (Tree.witness (35 / 96) false))))
        (Tree.split
          (Tree.witness (23 / 64) false)
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.witness (-16) true))
              (Tree.witness (67 / 192) false)))))
      (Tree.split
        (Tree.witness (-192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-96) true)
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.witness (5 / 16) false)))
          (Tree.witness (-192 / 5) true)))))

private theorem cover4LLLLRLLL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover4LLLLRLLLTree (by decide +kernel)

private def cover4LLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-12) true)
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (-16) true)))
          (Tree.witness (-71 / 192) true))
        (Tree.split
          (Tree.witness (-16) true)
          (Tree.witness (-19 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.witness (-96 / 7) true))
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (-192 / 5) true)))
          (Tree.witness (-79 / 192) true))
        (Tree.witness (-71 / 192) true)))
    (Tree.split
      (Tree.witness (-96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 7) true)
          (Tree.split
            (Tree.witness (-48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 7) true)
                    (Tree.witness (-57 / 64) false))
                  (Tree.witness (-19 / 48) true))
                (Tree.witness (-79 / 192) true))
              (Tree.witness (192) true))))
        (Tree.witness (-192 / 5) true))))

private theorem cover4LLLLRLLRL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover4LLLLRLLRLTree (by decide +kernel)

private def cover4LLLLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 8) false)
              (Tree.witness (-27 / 64) true))
            (Tree.witness (-13 / 32) true))
          (Tree.witness (-27 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24) true)
              (Tree.witness (-167 / 192) false))
            (Tree.split
              (Tree.witness (-16) true)
              (Tree.split
                (Tree.witness (-16) true)
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (-24) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 32) false)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (65 / 192) false)))
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.witness (67 / 192) false))))))
      (Tree.witness (23 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 16) true)
        (Tree.witness (-85 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.witness (-169 / 192) false))
            (Tree.witness (-7 / 16) true))
          (Tree.witness (-85 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-173 / 192) false)
                (Tree.witness (21 / 64) false))
              (Tree.witness (-181 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 3) false)
              (Tree.witness (-181 / 192) false))
            (Tree.split
              (Tree.witness (65 / 192) false)
              (Tree.witness (-179 / 192) false)))))))

private theorem cover4LLLLRLLRRLLL : Exterior false true true (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover4LLLLRLLRRLLLTree (by decide +kernel)

private def cover4LLLLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.witness (-24) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (71 / 192) false)
            (Tree.witness (96 / 49) false))
          (Tree.witness (3 / 8) false))
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 96) false)
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (11 / 32) false))))
          (Tree.split
            (Tree.witness (65 / 192) false)
            (Tree.split
              (Tree.witness (11 / 32) false)
              (Tree.split
                (Tree.witness (-15 / 32) true)
                (Tree.witness (21 / 64) false)))))))
    (Tree.split
      (Tree.witness (-7 / 16) true)
      (Tree.split
        (Tree.witness (-43 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.witness (11 / 32) false))
              (Tree.witness (-59 / 64) false))
            (Tree.witness (-11 / 24) true))
          (Tree.witness (-15 / 32) true)))))

private theorem cover4LLLLRLLRRLLR : Exterior false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover4LLLLRLLRRLLRTree (by decide +kernel)


private theorem cover4LLLLRLLRRLL : Exterior false true true (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4LLLLRLLRRLLL) (hr.symm ▸ cover4LLLLRLLRRLLR)

private def cover4LLLLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (71 / 192) false)
      (Tree.witness (-85 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-85 / 192) true)
        (Tree.witness (23 / 64) false))
      (Tree.witness (-89 / 192) true)))

private theorem cover4LLLLRLLRRLR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover4LLLLRLLRRLRTree (by decide +kernel)


private theorem cover4LLLLRLLRRL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4LLLLRLLRRLL) (hr.symm ▸ cover4LLLLRLLRRLR)

private def cover4LLLLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (21 / 64) false)
            (Tree.split
              (Tree.witness (21 / 64) false)
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.witness (59 / 192) false))))
          (Tree.witness (5 / 16) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192) true)
              (Tree.split
                (Tree.witness (-96) true)
                (Tree.witness (29 / 96) false)))
            (Tree.witness (192) true))
          (Tree.split
            (Tree.witness (21 / 64) false)
            (Tree.witness (192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 32) false)
          (Tree.split
            (Tree.witness (-175 / 192) false)
            (Tree.split
              (Tree.witness (-96) true)
              (Tree.witness (-181 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 29) true)
            (Tree.witness (192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96) true)
              (Tree.witness (-61 / 64) false))
            (Tree.witness (192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-179 / 192) false)
          (Tree.split
            (Tree.witness (-15 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-179 / 192) false)
                (Tree.witness (29 / 96) false))
              (Tree.witness (-187 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 24) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192) true)
                (Tree.split
                  (Tree.witness (-23 / 24) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-187 / 192) false)
                      (Tree.witness (48) true))
                    (Tree.witness (192 / 7) true))))
              (Tree.witness (-191 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-179 / 192) false)
                (Tree.witness (19 / 64) false))
              (Tree.witness (-191 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192) true)
                (Tree.witness (5 / 16) false))
              (Tree.witness (-95 / 96) false)))))))

private theorem cover4LLLLRLLRRRLL : Exterior false true true (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 cover4LLLLRLLRRRLLTree (by decide +kernel)

private def cover4LLLLRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-24) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 96) false)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (29 / 96) false)))
            (Tree.witness (-48) true)))
        (Tree.witness (-96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.witness (-89 / 96) false))
            (Tree.witness (-41 / 96) true)))
        (Tree.witness (-96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 96) false)
                      (Tree.split
                        (Tree.witness (31 / 96) false)
                        (Tree.witness (-91 / 96) false)))
                    (Tree.witness (31 / 96) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (61 / 192) false)
                        (Tree.witness (-47 / 48) false))
                      (Tree.witness (64) true))
                    (Tree.split
                      (Tree.witness (61 / 192) false)
                      (Tree.witness (64) true)))))
              (Tree.witness (-31 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (11 / 32) false)
                        (Tree.split
                          (Tree.witness (-15 / 16) false)
                          (Tree.witness (31 / 96) false)))
                      (Tree.witness (192) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (31 / 96) false)
                        (Tree.witness (-23 / 48) true))
                      (Tree.witness (-15 / 32) true)))
                  (Tree.witness (192) true)))
              (Tree.witness (-181 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96) true)
                (Tree.witness (5 / 16) false))
              (Tree.witness (-23 / 24) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.witness (192) true)))
              (Tree.witness (-47 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64) true)
              (Tree.witness (-63 / 64) false))
            (Tree.split
              (Tree.witness (-192) true)
              (Tree.witness (-61 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (48) true)
              (Tree.witness (-47 / 48) false))
            (Tree.witness (24) true))))))

private theorem cover4LLLLRLLRRRLR : Exterior false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 cover4LLLLRLLRRRLRTree (by decide +kernel)


private theorem cover4LLLLRLLRRRL : Exterior false true true (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover4LLLLRLLRRRLL) (hr.symm ▸ cover4LLLLRLLRRRLR)

private def cover4LLLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192) true)
        (Tree.witness (19 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96) true)
                  (Tree.split
                    (Tree.witness (-175 / 192) false)
                    (Tree.witness (96) true)))
                (Tree.witness (-15 / 16) false))
              (Tree.witness (-27 / 64) true))
            (Tree.witness (-7 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192) true)
                (Tree.witness (-179 / 192) false))
              (Tree.witness (64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64) true)
                (Tree.witness (-41 / 96) true))
              (Tree.split
                (Tree.witness (-192) true)
                (Tree.witness (-85 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 96) false)
                (Tree.witness (-31 / 32) false))
              (Tree.split
                (Tree.witness (59 / 192) false)
                (Tree.witness (-185 / 192) false)))
            (Tree.witness (59 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (59 / 192) false)
                (Tree.witness (-95 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (96) true)
                  (Tree.witness (9 / 32) false))
                (Tree.witness (-47 / 48) false)))
            (Tree.split
              (Tree.witness (19 / 64) false)
              (Tree.split
                (Tree.witness (9 / 32) false)
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.witness (53 / 192) false))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (59 / 192) false)
              (Tree.witness (-96) true))
            (Tree.witness (29 / 96) false))
          (Tree.witness (192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.witness (192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.witness (19 / 64) false))
                (Tree.witness (-181 / 192) false))
              (Tree.witness (-47 / 96) true))
            (Tree.witness (-95 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32) true)
                (Tree.witness (-61 / 64) false))
              (Tree.split
                (Tree.witness (192) true)
                (Tree.witness (-31 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 64) false)
                (Tree.witness (-47 / 96) true))
              (Tree.witness (-31 / 64) true)))))))

private theorem cover4LLLLRLLRRRR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover4LLLLRLLRRRRTree (by decide +kernel)


private theorem cover4LLLLRLLRRR : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover4LLLLRLLRRRL) (hr.symm ▸ cover4LLLLRLLRRRR)


private theorem cover4LLLLRLLRR : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4LLLLRLLRRL) (hr.symm ▸ cover4LLLLRLLRRR)


private theorem cover4LLLLRLLR : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4LLLLRLLRL) (hr.symm ▸ cover4LLLLRLLRR)


private theorem cover4LLLLRLL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LLLLRLLL) (hr.symm ▸ cover4LLLLRLLR)

private def cover4LLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 17) true)
              (Tree.split
                (Tree.witness (-192 / 17) true)
                (Tree.split
                  (Tree.witness (48 / 23) false)
                  (Tree.witness (-192 / 13) true))))
            (Tree.witness (-64 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.witness (-96 / 5) true)
              (Tree.split
                (Tree.witness (-192 / 13) true)
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (-1 / 2) true))))))
        (Tree.witness (-24) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 17) true)
              (Tree.witness (-77 / 192) true))
            (Tree.witness (-64 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-16) true)
              (Tree.witness (-85 / 192) true))
            (Tree.split
              (Tree.witness (-192 / 13) true)
              (Tree.witness (-77 / 192) true))))
        (Tree.witness (-24) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-192 / 13) true))
                (Tree.split
                  (Tree.witness (64 / 33) false)
                  (Tree.split
                    (Tree.witness (192 / 95) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-24) true)
                        (Tree.witness (-31 / 64) true))
                      (Tree.witness (-31 / 64) true)))))
              (Tree.witness (-11 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 5) true)
                (Tree.witness (96 / 49) false))
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (96 / 55) false))))
          (Tree.witness (-11 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-64) true)
                        (Tree.witness (-31 / 64) true))
                      (Tree.witness (192) true))
                    (Tree.witness (-23 / 48) true))
                  (Tree.witness (192) true))))
            (Tree.witness (-96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64) true)
              (Tree.split
                (Tree.witness (-64) true)
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.witness (192 / 5) true))))
            (Tree.witness (96) true))))))

private theorem cover4LLLLRLR : Exterior false true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover4LLLLRLRTree (by decide +kernel)


private theorem cover4LLLLRL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4LLLLRLL) (hr.symm ▸ cover4LLLLRLR)

private def cover4LLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 64) false)
            (Tree.split
              (Tree.witness (-64 / 5) true)
              (Tree.witness (-13 / 32) true)))
          (Tree.witness (-27 / 64) true))
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.split
            (Tree.witness (7 / 24) false)
            (Tree.witness (-192 / 5) true))))
      (Tree.split
        (Tree.witness (17 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (21 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 3) true)
                (Tree.witness (61 / 192) false))
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.witness (19 / 64) false))))
          (Tree.witness (19 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 24) false)
                (Tree.witness (7 / 24) false))
              (Tree.witness (-23 / 64) true))
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.witness (-37 / 96) true)))
          (Tree.split
            (Tree.witness (25 / 96) false)
            (Tree.split
              (Tree.witness (53 / 192) false)
              (Tree.witness (-7 / 16) true)))))
      (Tree.split
        (Tree.witness (-11 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 48) false)
                        (Tree.witness (-11 / 24) true))
                      (Tree.witness (-7 / 16) true))
                    (Tree.witness (-29 / 64) true)))
                (Tree.witness (55 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-89 / 192) true)
                  (Tree.witness (-96) true))
                (Tree.witness (55 / 192) false))
              (Tree.witness (-11 / 24) true)))
          (Tree.witness (9 / 32) false)))))

private theorem cover4LLLLRRL : Exterior false true true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover4LLLLRRLTree (by decide +kernel)

private def cover4LLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 13) true)
          (Tree.witness (-89 / 192) true))
        (Tree.witness (-24) true))
      (Tree.split
        (Tree.witness (-23 / 48) true)
        (Tree.split
          (Tree.witness (-64) true)
          (Tree.witness (-103 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.witness (-89 / 192) true)))
          (Tree.witness (-91 / 192) true))
        (Tree.split
          (Tree.witness (-64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48) true)
              (Tree.witness (-15 / 32) true))
            (Tree.witness (48) true))))
      (Tree.split
        (Tree.witness (-31 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.witness (-101 / 192) true))
              (Tree.witness (-95 / 192) true))
            (Tree.split
              (Tree.witness (-192) true)
              (Tree.witness (-33 / 64) true)))
          (Tree.witness (-101 / 192) true)))))

private theorem cover4LLLLRRR : Exterior false true true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover4LLLLRRRTree (by decide +kernel)


private theorem cover4LLLLRR : Exterior false true true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4LLLLRRL) (hr.symm ▸ cover4LLLLRRR)


private theorem cover4LLLLR : Exterior false true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4LLLLRL) (hr.symm ▸ cover4LLLLRR)


private theorem cover4LLLL : Exterior false true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4LLLLL) (hr.symm ▸ cover4LLLLR)

private def cover4LLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (83 / 192) false)
          (Tree.split
            (Tree.witness (64 / 37) false)
            (Tree.witness (67 / 192) false)))
        (Tree.witness (96 / 59) false))
      (Tree.witness (192 / 115) false))
    (Tree.split
      (Tree.split
        (Tree.witness (37 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.witness (83 / 192) false))
            (Tree.witness (25 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (12 / 7) false)
              (Tree.witness (67 / 192) false))
            (Tree.witness (31 / 96) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 17) false)
            (Tree.witness (77 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 107) false)
              (Tree.split
                (Tree.witness (67 / 192) false)
                (Tree.witness (16 / 9) false)))
            (Tree.witness (35 / 96) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 17) false)
            (Tree.split
              (Tree.witness (192 / 109) false)
              (Tree.split
                (Tree.witness (13 / 32) false)
                (Tree.witness (96 / 55) false))))
          (Tree.witness (96 / 61) false)))))

private theorem cover4LLLRL : Exterior false true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover4LLLRLTree (by decide +kernel)

private def cover4LLLRRLLLTree : Tree :=
  (Tree.witness (11 / 32) false)

private theorem cover4LLLRRLLL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover4LLLRRLLLTree (by decide +kernel)

private def cover4LLLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (67 / 192) false)
      (Tree.split
        (Tree.witness (11 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 109) false)
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.witness (65 / 192) false)))
          (Tree.witness (1 / 3) false))))
    (Tree.witness (67 / 192) false))

private theorem cover4LLLRRLLRLL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover4LLLRRLLRLLTree (by decide +kernel)

private def cover4LLLRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (7 / 24) false)
    (Tree.split
      (Tree.split
        (Tree.witness (59 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 96) false)
            (Tree.split
              (Tree.witness (55 / 192) false)
              (Tree.witness (-191 / 192) false)))
          (Tree.witness (55 / 192) false)))
      (Tree.witness (17 / 64) false)))

private theorem cover4LLLRRLLRLRLL : Exterior false true true (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover4LLLRRLLRLRLLTree (by decide +kernel)

private def cover4LLLRRLLRLRLRLTree : Tree :=
  (Tree.witness (5 / 16) false)

private theorem cover4LLLRRLLRLRLRL : Exterior false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 cover4LLLRRLLRLRLRLTree (by decide +kernel)

private def cover4LLLRRLLRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 96) false)
        (Tree.split
          (Tree.witness (-23 / 24) false)
          (Tree.witness (7 / 24) false)))
      (Tree.split
        (Tree.witness (61 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 19) false)
            (Tree.split
              (Tree.witness (96 / 59) false)
              (Tree.split
                (Tree.witness (-185 / 192) false)
                (Tree.witness (192 / 113) false))))
          (Tree.witness (29 / 96) false))))
    (Tree.split
      (Tree.witness (29 / 96) false)
      (Tree.split
        (Tree.witness (29 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.split
              (Tree.split
                (Tree.witness (59 / 192) false)
                (Tree.witness (-1 / 2) true))
              (Tree.witness (-97 / 192) true)))
          (Tree.witness (7 / 24) false)))))

private theorem cover4LLLRRLLRLRLRRLL : Exterior false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 cover4LLLRRLLRLRLRRLLTree (by decide +kernel)

private def cover4LLLRRLLRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 96) false)
        (Tree.split
          (Tree.witness (-1) false)
          (Tree.witness (9 / 32) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.witness (5 / 16) false))
            (Tree.witness (48) true))
          (Tree.witness (9 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 96) false)
                (Tree.witness (96 / 53) false))
              (Tree.split
                (Tree.witness (-95 / 96) false)
                (Tree.split
                  (Tree.witness (24 / 13) false)
                  (Tree.witness (-1) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.witness (192 / 103) false))
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.witness (-1) false)))))
          (Tree.split
            (Tree.witness (19 / 64) false)
            (Tree.split
              (Tree.witness (16 / 9) false)
              (Tree.witness (7 / 24) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (9 / 32) false)
        (Tree.split
          (Tree.witness (-191 / 192) false)
          (Tree.witness (13 / 48) false)))
      (Tree.split
        (Tree.witness (29 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64) true)
                    (Tree.witness (55 / 192) false))
                  (Tree.witness (-1) false)))
              (Tree.split
                (Tree.witness (19 / 64) false)
                (Tree.witness (-97 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-191 / 192) false)
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.witness (-1) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (55 / 192) false)
                  (Tree.witness (-1) false))
                (Tree.split
                  (Tree.witness (29 / 96) false)
                  (Tree.witness (-1) false)))))
          (Tree.witness (53 / 192) false)))))

private theorem cover4LLLRRLLRLRLRRLR : Exterior false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (3 / 4), (1)⟩ : Box) 0 cover4LLLRRLLRLRLRRLRTree (by decide +kernel)


private theorem cover4LLLRRLLRLRLRRL : Exterior false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover4LLLRRLLRLRLRRLL) (hr.symm ▸ cover4LLLRRLLRLRLRRLR)

private def cover4LLLRRLLRLRLRRRTree : Tree :=
  (Tree.witness (9 / 32) false)

private theorem cover4LLLRRLLRLRLRRR : Exterior false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) 4 cover4LLLRRLLRLRLRRRTree (by decide +kernel)


private theorem cover4LLLRRLLRLRLRR : Exterior false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover4LLLRRLLRLRLRRL) (hr.symm ▸ cover4LLLRRLLRLRLRRR)


private theorem cover4LLLRRLLRLRLR : Exterior false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover4LLLRRLLRLRLRL) (hr.symm ▸ cover4LLLRRLLRLRLRR)


private theorem cover4LLLRRLLRLRL : Exterior false true true (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover4LLLRRLLRLRLL) (hr.symm ▸ cover4LLLRRLLRLRLR)

private def cover4LLLRRLLRLRRTree : Tree :=
  (Tree.witness (29 / 96) false)

private theorem cover4LLLRRLLRLRR : Exterior false true true (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover4LLLRRLLRLRRTree (by decide +kernel)


private theorem cover4LLLRRLLRLR : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover4LLLRRLLRLRL) (hr.symm ▸ cover4LLLRRLLRLRR)


private theorem cover4LLLRRLLRL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4LLLRRLLRLL) (hr.symm ▸ cover4LLLRRLLRLR)

private def cover4LLLRRLLRRTree : Tree :=
  (Tree.witness (29 / 96) false)

private theorem cover4LLLRRLLRR : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover4LLLRRLLRRTree (by decide +kernel)


private theorem cover4LLLRRLLR : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4LLLRRLLRL) (hr.symm ▸ cover4LLLRRLLRR)


private theorem cover4LLLRRLL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LLLRRLLL) (hr.symm ▸ cover4LLLRRLLR)

private def cover4LLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (35 / 96) false)
          (Tree.witness (192 / 109) false))
        (Tree.split
          (Tree.witness (67 / 192) false)
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.split
                  (Tree.witness (-48) true)
                  (Tree.witness (-103 / 192) true)))
              (Tree.witness (11 / 32) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.witness (59 / 192) false)))
          (Tree.witness (-192 / 5) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.witness (19 / 64) false))
            (Tree.witness (67 / 192) false))
          (Tree.split
            (Tree.witness (-32) true)
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.split
                (Tree.witness (31 / 96) false)
                (Tree.witness (-96) true)))))))
    (Tree.split
      (Tree.witness (67 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 24) false)
          (Tree.split
            (Tree.witness (1 / 192) true)
            (Tree.witness (96 / 65) false)))
        (Tree.witness (59 / 192) false))))

private theorem cover4LLLRRLRL : Exterior false true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover4LLLRRLRLTree (by decide +kernel)

private def cover4LLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 109) false)
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 48) false)
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.witness (11 / 32) false)))
          (Tree.witness (64 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 103) false)
              (Tree.witness (7 / 24) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 35) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 53) false)
                      (Tree.witness (64 / 41) false))
                    (Tree.witness (96 / 53) false)))
                (Tree.split
                  (Tree.witness (64 / 35) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192) true)
                        (Tree.witness (9 / 32) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-95 / 192) true)
                          (Tree.witness (32) true))
                        (Tree.witness (192 / 115) false)))
                    (Tree.witness (96 / 53) false))))
              (Tree.witness (192 / 113) false)))
          (Tree.witness (192 / 107) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (61 / 192) false)
                (Tree.witness (24) true))
              (Tree.witness (53 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (29 / 96) false)
                      (Tree.witness (-17 / 32) true))
                    (Tree.witness (-17 / 32) true))
                  (Tree.witness (-103 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64) true)
                        (Tree.witness (13 / 48) false))
                      (Tree.split
                        (Tree.witness (-101 / 192) true)
                        (Tree.witness (9 / 32) false)))
                    (Tree.split
                      (Tree.witness (192 / 5) true)
                      (Tree.witness (-35 / 64) true)))
                  (Tree.witness (-103 / 192) true)))
              (Tree.witness (55 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (64) true)
              (Tree.split
                (Tree.witness (31 / 96) false)
                (Tree.split
                  (Tree.witness (32) true)
                  (Tree.witness (-55 / 96) true))))
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.witness (192 / 115) false))))))
    (Tree.split
      (Tree.witness (48 / 31) false)
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 48) false)
          (Tree.witness (48 / 29) false))
        (Tree.witness (19 / 64) false))))

private theorem cover4LLLRRLRR : Exterior false true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover4LLLRRLRRTree (by decide +kernel)


private theorem cover4LLLRRLR : Exterior false true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4LLLRRLRL) (hr.symm ▸ cover4LLLRRLRR)


private theorem cover4LLLRRL : Exterior false true true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4LLLRRLL) (hr.symm ▸ cover4LLLRRLR)

private def cover4LLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (61 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (59 / 192) false)
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-113 / 192) true)))
        (Tree.witness (5 / 16) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 64) false)
              (Tree.split
                (Tree.witness (35 / 96) false)
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (35 / 96) false))))
            (Tree.witness (-1 / 2) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 192) false)
                (Tree.split
                  (Tree.witness (-53 / 96) true)
                  (Tree.witness (25 / 96) false)))
              (Tree.witness (-9 / 16) true))
            (Tree.witness (-55 / 96) true)))
        (Tree.witness (31 / 96) false))))

private theorem cover4LLLRRR : Exterior false true true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover4LLLRRRTree (by decide +kernel)


private theorem cover4LLLRR : Exterior false true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4LLLRRL) (hr.symm ▸ cover4LLLRRR)


private theorem cover4LLLR : Exterior false true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4LLLRL) (hr.symm ▸ cover4LLLRR)


private theorem cover4LLL : Exterior false true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover4LLLL) (hr.symm ▸ cover4LLLR)

public theorem cover4LLL_checked : Exterior false true true (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover4LLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLLTree : Tree :=
  (Tree.witness (-48 / 37) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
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
                        (Tree.witness (-48 / 37) false)))
                    (Tree.witness (29 / 192) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-192 / 149) false))
            (Tree.split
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
                          (Tree.witness (29 / 192) false))
                        (Tree.witness (-48 / 37) false))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-48 / 37) false)
                            (Tree.split
                              (Tree.witness (-48 / 37) false)
                              (Tree.split
                                (Tree.witness (-1638027 / 6250000) true)
                                (Tree.split
                                  (Tree.split
                                    (Tree.split
                                      (Tree.witness (15679283 / 100000000) false)
                                      (Tree.witness (-1638027 / 6250000) true))
                                    (Tree.witness (15679283 / 100000000) false))
                                  (Tree.witness (-48 / 37) false)))))
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (-48 / 37) false)
                              (Tree.witness (15679283 / 100000000) false))))
                        (Tree.witness (-48 / 37) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (-48 / 37) false)
                              (Tree.witness (15679283 / 100000000) false)))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (-48 / 37) false)
                              (Tree.witness (15679283 / 100000000) false)))
                          (Tree.witness (15679283 / 100000000) false))))))
                (Tree.witness (29 / 192) false))
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-59 / 96) true)))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-192 / 149) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-48 / 37) false)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-48 / 37) false)
                                (Tree.witness (192 / 41) true))
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (192 / 41) true)
                                  (Tree.witness (-48 / 37) false))
                                (Tree.witness (192 / 41) true))))
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (-48 / 37) false)
                              (Tree.witness (15679283 / 100000000) false))))
                        (Tree.witness (-48 / 37) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (192 / 41) true)))
                        (Tree.witness (-59 / 96) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (-59 / 96) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-48 / 37) false))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-48 / 37) false)))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-119 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-64 / 49) false))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (32 / 7) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-53 / 192) true))
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-53 / 192) true))))
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-9 / 32) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-64 / 49) false)
                          (Tree.witness (-121 / 192) true)))))
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (32 / 7) true))))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-53 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (32 / 7) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (32 / 7) true))))))
        (Tree.witness (32 / 7) true)))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-9 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-1638027 / 6250000) true))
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
                        (Tree.witness (32 / 7) true)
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
                          (Tree.witness (-13 / 48) true))
                        (Tree.split
                          (Tree.witness (-5 / 8) true)
                          (Tree.witness (-53 / 192) true))))))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 43) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-96 / 73) false))
            (Tree.witness (-64 / 49) false))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-5 / 8) true))))
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.witness (32 / 7) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-96 / 73) false))
                    (Tree.witness (32 / 7) true)))))
            (Tree.witness (-64 / 49) false))))
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true)))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-53 / 192) true))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-53 / 192) true))))
        (Tree.witness (192 / 43) true)))
    (Tree.witness (-53 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-13 / 48) true)))
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-121 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true)))
          (Tree.witness (-53 / 192) true))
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
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-5 / 8) true)))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (192 / 43) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRLL : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-121 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-121 / 192) true)))
            (Tree.witness (9 / 64) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.witness (-53 / 192) true))
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.witness (-53 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.witness (32 / 7) true)))
      (Tree.split
        (Tree.witness (-121 / 192) true)
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-61 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRLR : Exterior false true false (⟨(-41 / 256), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-41 / 256), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) 0 = (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) 0 = (⟨(-41 / 256), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRRTree : Tree :=
  (Tree.witness (-53 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (41 / 128), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (41 / 128), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (83 / 128), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (83 / 128), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true)))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-121 / 192) true)))))
          (Tree.witness (-121 / 192) true))
        (Tree.witness (-121 / 192) true))
      (Tree.witness (-121 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-119 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (83 / 128), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (83 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-5 / 8) true))))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-13 / 48) true)))
          (Tree.split
            (Tree.witness (-5 / 8) true)
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-121 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 8) true)
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-121 / 192) true))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true))))
          (Tree.witness (-61 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-61 / 96) true))))
          (Tree.witness (-61 / 96) true))
        (Tree.witness (-61 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-9 / 32) true)))))
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.witness (-9 / 32) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (83 / 128), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (83 / 128), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (83 / 128), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (83 / 128), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (32 / 7) true))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRRTree : Tree :=
  (Tree.witness (32 / 7) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLRTree : Tree :=
  (Tree.witness (192 / 43) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRL
private def cover7LRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.witness (-1 / 12) true))
            (Tree.split
              (Tree.witness (-13 / 16) true)
              (Tree.witness (-1 / 12) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 24) true)
              (Tree.witness (-17 / 192) true))
            (Tree.witness (-151 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 5) true)
          (Tree.split
            (Tree.witness (96) true)
            (Tree.witness (31 / 32) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 48) true)
                (Tree.split
                  (Tree.witness (-17 / 192) true)
                  (Tree.witness (-1 / 8) true)))
              (Tree.witness (-11 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-157 / 192) true)
                (Tree.split
                  (Tree.witness (-17 / 192) true)
                  (Tree.witness (-85 / 96) true)))
              (Tree.witness (-7 / 64) true)))
          (Tree.split
            (Tree.witness (-19 / 192) true)
            (Tree.witness (-3 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 67) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 143) false)
                (Tree.witness (-5 / 96) true))
              (Tree.witness (96 / 67) false))
            (Tree.witness (64 / 47) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 192) true)
              (Tree.witness (64 / 41) false))
            (Tree.witness (64 / 47) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 32) true)
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.witness (-25 / 192) true))))
            (Tree.split
              (Tree.witness (-3 / 32) true)
              (Tree.witness (192 / 139) false)))))
      (Tree.split
        (Tree.witness (96 / 85) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 96) true)
            (Tree.split
              (Tree.witness (-23 / 192) true)
              (Tree.witness (1) false)))
          (Tree.split
            (Tree.witness (-1 / 8) true)
            (Tree.witness (-23 / 192) true))))))

private theorem cover7LRLLLLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover7LRLLLLLTree (by decide +kernel)

private def cover7LRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1 / 16) true)
      (Tree.split
        (Tree.witness (59 / 64) false)
        (Tree.witness (-19 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (95 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 49) false)
            (Tree.split
              (Tree.witness (-5 / 48) true)
              (Tree.witness (48 / 35) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 192) true)
              (Tree.witness (4 / 3) false))
            (Tree.witness (-3 / 32) true))))
      (Tree.split
        (Tree.witness (175 / 192) false)
        (Tree.witness (-11 / 96) true))))

private theorem cover7LRLLLLR : Exterior false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover7LRLLLLRTree (by decide +kernel)


private theorem cover7LRLLLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7LRLLLLL) (hr.symm ▸ cover7LRLLLLR)

private def cover7LRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 96) true)
          (Tree.witness (53 / 192) false))
        (Tree.split
          (Tree.witness (-151 / 192) true)
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.witness (64 / 53) false)
              (Tree.witness (-151 / 192) true)))))
      (Tree.witness (-145 / 192) true))
    (Tree.witness (-151 / 192) true))

private theorem cover7LRLLLRLLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover7LRLLLRLLLTree (by decide +kernel)

private def cover7LRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48) true)
                (Tree.witness (23 / 96) false))
              (Tree.split
                (Tree.witness (-5 / 64) true)
                (Tree.witness (-77 / 96) true)))
            (Tree.witness (-96) true))
          (Tree.split
            (Tree.witness (15 / 64) false)
            (Tree.witness (96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 167) false)
              (Tree.witness (-5 / 6) true))
            (Tree.witness (91 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (6 / 5) false)
              (Tree.witness (-1 / 12) true))
            (Tree.witness (91 / 96) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-151 / 192) true)
            (Tree.split
              (Tree.witness (1 / 4) false)
              (Tree.witness (11 / 48) false)))
          (Tree.witness (5 / 24) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (1) false)
                (Tree.witness (-7 / 8) true))
              (Tree.witness (-167 / 192) true)))
          (Tree.split
            (Tree.witness (11 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (63 / 64) false)
                (Tree.witness (11 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.witness (91 / 96) false))
                (Tree.witness (-27 / 32) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 6) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96) true)
                (Tree.witness (-51 / 64) true))
              (Tree.witness (-167 / 192) true)))
          (Tree.split
            (Tree.witness (-7 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 8) true)
                (Tree.split
                  (Tree.witness (-1 / 8) true)
                  (Tree.witness (192 / 11) true)))
              (Tree.witness (-7 / 48) true))))
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.split
            (Tree.witness (-161 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-167 / 192) true)
                    (Tree.witness (-23 / 192) true))
                  (Tree.witness (-27 / 32) true)))
              (Tree.witness (-43 / 48) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-83 / 96) true)
          (Tree.split
            (Tree.witness (-163 / 192) true)
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (-57 / 64) true))))
        (Tree.witness (-85 / 96) true))))

private theorem cover7LRLLLRLLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover7LRLLLRLLRTree (by decide +kernel)


private theorem cover7LRLLLRLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7LRLLLRLLL) (hr.symm ▸ cover7LRLLLRLLR)

private def cover7LRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 64) false)
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.witness (-3 / 4) true)))
              (Tree.witness (48 / 41) false))
            (Tree.witness (96 / 71) false)))
        (Tree.witness (15 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.witness (-19 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 96) false)
                    (Tree.witness (16 / 11) false))
                  (Tree.witness (-137 / 192) true))
                (Tree.witness (48 / 7) true))
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.split
                  (Tree.witness (-23 / 192) true)
                  (Tree.witness (19 / 96) false)))))
          (Tree.split
            (Tree.witness (-145 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 11) true)
                  (Tree.witness (-3 / 4) true))
                (Tree.witness (-73 / 96) true))
              (Tree.split
                (Tree.witness (64 / 51) false)
                (Tree.split
                  (Tree.witness (192 / 23) true)
                  (Tree.witness (-77 / 96) true))))))
        (Tree.witness (-35 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (43 / 192) false)
          (Tree.witness (192 / 169) false))
        (Tree.witness (7 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 192) true)
            (Tree.witness (35 / 192) false))
          (Tree.split
            (Tree.witness (-11 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (6 / 5) false)
                (Tree.witness (-7 / 48) true))
              (Tree.split
                (Tree.witness (59 / 64) false)
                (Tree.witness (-11 / 64) true)))))
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (-85 / 96) true)))
            (Tree.witness (35 / 192) false))))))

private theorem cover7LRLLLRLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover7LRLLLRLRTree (by decide +kernel)


private theorem cover7LRLLLRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7LRLLLRLL) (hr.symm ▸ cover7LRLLLRLR)

private def cover7LRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 64) true)
        (Tree.split
          (Tree.witness (-51 / 64) true)
          (Tree.split
            (Tree.witness (-5 / 6) true)
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.split
                (Tree.witness (25 / 96) false)
                (Tree.witness (-163 / 192) true))))))
      (Tree.witness (-13 / 16) true))
    (Tree.split
      (Tree.split
        (Tree.witness (23 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 48) true)
              (Tree.split
                (Tree.witness (31 / 32) false)
                (Tree.witness (-15 / 16) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (49 / 192) false)
                (Tree.witness (-85 / 96) true))
              (Tree.split
                (Tree.witness (185 / 192) false)
                (Tree.split
                  (Tree.witness (175 / 192) false)
                  (Tree.witness (-181 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 48) true)
              (Tree.witness (89 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 64) false)
                (Tree.witness (-169 / 192) true))
              (Tree.witness (89 / 96) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-175 / 192) true)
            (Tree.witness (-7 / 64) true))
          (Tree.witness (-5 / 48) true))
        (Tree.witness (-89 / 96) true))))

private theorem cover7LRLLLRRL : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover7LRLLLRRLTree (by decide +kernel)

private def cover7LRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 73) false)
              (Tree.split
                (Tree.witness (-7 / 96) true)
                (Tree.split
                  (Tree.witness (-71 / 96) true)
                  (Tree.witness (-13 / 192) true))))
            (Tree.witness (1) false))
          (Tree.witness (191 / 192) false))
        (Tree.split
          (Tree.witness (-1 / 16) true)
          (Tree.witness (23 / 24) false)))
      (Tree.witness (25 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 96) true)
              (Tree.witness (-53 / 64) true))
            (Tree.witness (-5 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 41) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (1) false)
              (Tree.witness (32 / 5) true))))
        (Tree.split
          (Tree.witness (-19 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 12) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 192) true)
                    (Tree.witness (31 / 32) false))
                  (Tree.witness (-5 / 64) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-3 / 32) true))))
      (Tree.split
        (Tree.witness (-145 / 192) true)
        (Tree.split
          (Tree.witness (-13 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-145 / 192) true)
                  (Tree.split
                    (Tree.witness (-49 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (187 / 192) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (63 / 64) false))))
                (Tree.witness (-25 / 32) true))
              (Tree.witness (-77 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 59) false)
                  (Tree.split
                    (Tree.witness (-5 / 48) true)
                    (Tree.witness (15 / 16) false)))
                (Tree.witness (-51 / 64) true))
              (Tree.witness (-53 / 64) true)))))))

private theorem cover7LRLLLRRRL : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover7LRLLLRRRLTree (by decide +kernel)

private def cover7LRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15 / 16) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 48) false)
            (Tree.witness (91 / 96) false))
          (Tree.witness (7 / 32) false))
        (Tree.witness (191 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (59 / 64) false)
              (Tree.witness (-7 / 48) true))
            (Tree.witness (29 / 32) false)))
        (Tree.witness (-23 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-167 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (179 / 192) false)
                (Tree.witness (-43 / 48) true))
              (Tree.witness (-61 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.witness (-83 / 96) true))
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.split
                (Tree.witness (-31 / 192) true)
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-161 / 192) true)
            (Tree.split
              (Tree.witness (91 / 96) false)
              (Tree.witness (-31 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.split
                (Tree.witness (-9 / 64) true)
                (Tree.witness (-173 / 192) true)))
            (Tree.split
              (Tree.witness (169 / 192) false)
              (Tree.witness (-7 / 48) true)))))))

private theorem cover7LRLLLRRRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover7LRLLLRRRRTree (by decide +kernel)


private theorem cover7LRLLLRRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7LRLLLRRRL) (hr.symm ▸ cover7LRLLLRRRR)


private theorem cover7LRLLLRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7LRLLLRRL) (hr.symm ▸ cover7LRLLLRRR)


private theorem cover7LRLLLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7LRLLLRL) (hr.symm ▸ cover7LRLLLRR)


private theorem cover7LRLLL : Exterior false false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7LRLLLL) (hr.symm ▸ cover7LRLLLR)

private def cover7LRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.witness (24 / 13) false))
            (Tree.witness (-167 / 192) true))
          (Tree.witness (-5 / 6) true))
        (Tree.witness (12 / 7) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 48) true)
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.witness (-89 / 96) true))))
            (Tree.witness (-59 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-175 / 192) true)
              (Tree.split
                (Tree.witness (-169 / 192) true)
                (Tree.witness (-11 / 64) true)))
            (Tree.witness (-179 / 192) true)))
        (Tree.witness (-91 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 19) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.witness (-9 / 64) true)
                  (Tree.witness (192 / 101) false)))
              (Tree.witness (48 / 29) false))
            (Tree.witness (32 / 5) true)))
        (Tree.witness (192 / 107) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 32) true)
                  (Tree.witness (48 / 25) false))
                (Tree.witness (-35 / 192) true))
              (Tree.witness (-11 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 192) true)
                  (Tree.witness (-11 / 12) true))
                (Tree.witness (-11 / 64) true))
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (-35 / 192) true))))
          (Tree.split
            (Tree.witness (-1 / 6) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.witness (-17 / 96) true))
              (Tree.witness (-11 / 64) true))))
        (Tree.split
          (Tree.witness (12 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 13) false)
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (16 / 9) false)))
              (Tree.witness (192 / 115) false))
            (Tree.split
              (Tree.witness (-187 / 192) true)
              (Tree.witness (32 / 21) false)))))))

private theorem cover7LRLLRLL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover7LRLLRLLTree (by decide +kernel)

private def cover7LRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-43 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-25 / 192) true)
                  (Tree.witness (-15 / 16) true)))
              (Tree.witness (6) true)))
          (Tree.witness (6) true))
        (Tree.witness (64 / 39) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 48) true)
                (Tree.witness (-11 / 64) true))
              (Tree.witness (64 / 55) false))
            (Tree.split
              (Tree.witness (-25 / 192) true)
              (Tree.witness (96 / 85) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-175 / 192) true)
              (Tree.witness (-11 / 64) true))
            (Tree.witness (-5 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (8 / 5) false))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (64 / 49) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-95 / 96) true)))
            (Tree.witness (-185 / 192) true))))))

private theorem cover7LRLLRLR : Exterior false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover7LRLLRLRTree (by decide +kernel)


private theorem cover7LRLLRL : Exterior false false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7LRLLRLL) (hr.symm ▸ cover7LRLLRLR)

private def cover7LRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-83 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 16) true)
            (Tree.witness (16 / 9) false))
          (Tree.witness (-31 / 32) true))
        (Tree.witness (-23 / 24) true)))
    (Tree.witness (-29 / 32) true))

private theorem cover7LRLLRRLL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover7LRLLRRLLTree (by decide +kernel)

private def cover7LRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.witness (-53 / 64) true))
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.split
                    (Tree.witness (-1 / 6) true)
                    (Tree.witness (-79 / 96) true)))
                (Tree.witness (16 / 3) true))))
          (Tree.witness (6) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-83 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-53 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-57 / 64) true)
                      (Tree.witness (64 / 41) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-57 / 64) true)))))
          (Tree.witness (-41 / 48) true)))
      (Tree.split
        (Tree.witness (12 / 7) false)
        (Tree.split
          (Tree.witness (48 / 29) false)
          (Tree.split
            (Tree.witness (-31 / 32) true)
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 6) true)
                (Tree.witness (-43 / 48) true))
              (Tree.witness (-37 / 192) true))
            (Tree.witness (-3 / 16) true))
          (Tree.split
            (Tree.witness (-175 / 192) true)
            (Tree.witness (-11 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-169 / 192) true))
              (Tree.witness (-19 / 96) true)))
          (Tree.witness (-83 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 64) true)
                (Tree.witness (64 / 37) false))
              (Tree.witness (-185 / 192) true))
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.witness (-1 / 4) true)))
          (Tree.split
            (Tree.witness (-191 / 192) true)
            (Tree.split
              (Tree.witness (64 / 41) false)
              (Tree.witness (-23 / 24) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-47 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 48) true)
                    (Tree.witness (-181 / 192) true))
                  (Tree.witness (-181 / 192) true))
                (Tree.witness (192 / 119) false))
              (Tree.witness (-23 / 96) true)))
          (Tree.witness (-47 / 48) true)))))

private theorem cover7LRLLRRLR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover7LRLLRRLRTree (by decide +kernel)


private theorem cover7LRLLRRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7LRLLRRLL) (hr.symm ▸ cover7LRLLRRLR)

private def cover7LRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-179 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.witness (-83 / 96) true))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-181 / 192) true)
              (Tree.witness (-11 / 64) true))
            (Tree.split
              (Tree.witness (-23 / 24) true)
              (Tree.witness (-17 / 96) true)))
          (Tree.witness (-89 / 96) true))
        (Tree.witness (-187 / 192) true))))

private theorem cover7LRLLRRR : Exterior false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover7LRLLRRRTree (by decide +kernel)


private theorem cover7LRLLRR : Exterior false false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7LRLLRRL) (hr.symm ▸ cover7LRLLRRR)


private theorem cover7LRLLR : Exterior false false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover7LRLLRL) (hr.symm ▸ cover7LRLLRR)


private theorem cover7LRLL : Exterior false false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRLLL) (hr.symm ▸ cover7LRLLR)

public theorem cover7LRLL_checked : Exterior false false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover7LRLL

end CFM.Six.PhaseCover
