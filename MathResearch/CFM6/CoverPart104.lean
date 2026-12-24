module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4LRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (103 / 192) false)
            (Tree.split
              (Tree.witness (-192 / 185) true)
              (Tree.witness (35 / 64) false)))
          (Tree.witness (13 / 24) false))
        (Tree.witness (-24 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.witness (1 / 2) false)
                (Tree.witness (-50000000 / 18699419) false)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (95 / 192) false))
                      (Tree.witness (-192 / 167) true))
                    (Tree.witness (-192 / 173) true))
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.witness (-50000000 / 18699419) false))))
          (Tree.witness (-32 / 27) true))
        (Tree.witness (-50000000 / 18699419) false)))
    (Tree.split
      (Tree.witness (33 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (91 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (95 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (29 / 64) false))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.split
                          (Tree.witness (89 / 192) false)
                          (Tree.witness (-50000000 / 18699419) false))))
                    (Tree.split
                      (Tree.witness (23 / 48) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (89 / 192) false))))
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.witness (29 / 64) false)))
          (Tree.split
            (Tree.witness (29 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (11 / 24) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) false)
                        (Tree.witness (43 / 96) false)))
                    (Tree.witness (89 / 192) false))
                  (Tree.witness (11 / 24) false)))
              (Tree.witness (85 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (43 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15 / 32) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (83 / 192) false)))
          (Tree.witness (29 / 64) false)))))

private theorem cover4LRLLLRRL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover4LRLLLRRLTree (by decide +kernel)

private def cover4LRLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 61) true)
                (Tree.witness (192 / 23) true))
              (Tree.witness (-192 / 181) true))
            (Tree.witness (-192 / 181) true))
          (Tree.witness (-64 / 59) true))
        (Tree.split
          (Tree.witness (96 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-12 / 11) true)
                  (Tree.witness (192 / 19) true))
                (Tree.witness (12 / 7) false))
              (Tree.split
                (Tree.witness (-64 / 57) true)
                (Tree.split
                  (Tree.witness (-12 / 11) true)
                  (Tree.witness (192 / 23) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 181) true)
                  (Tree.witness (13 / 24) false))
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (8) true)))
              (Tree.witness (-96 / 85) true)))))
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (6) true)
            (Tree.witness (-21 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 61) true)
        (Tree.split
          (Tree.witness (107 / 192) false)
          (Tree.witness (-64 / 57) true)))
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 43) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-64 / 55) true)
                (Tree.witness (-21 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 55) true)
                (Tree.witness (-17 / 48) true))
              (Tree.split
                (Tree.witness (-48 / 43) true)
                (Tree.witness (-11 / 32) true))))))))

private theorem cover4LRLLLRRRLLL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover4LRLLLRRRLLLTree (by decide +kernel)

private def cover4LRLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 31) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 13) true)
              (Tree.witness (7 / 12) false))
            (Tree.witness (-24 / 23) true))
          (Tree.witness (-96 / 85) true)))
      (Tree.split
        (Tree.witness (-1 / 3) true)
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.witness (-11 / 32) true))))
    (Tree.split
      (Tree.witness (-96 / 91) true)
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 61) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-48 / 43) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (-192 / 169) true))
            (Tree.witness (-50000000 / 38852541) true))))))

private theorem cover4LRLLLRRRLLR : Exterior false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 cover4LRLLLRRRLLRTree (by decide +kernel)


private theorem cover4LRLLLRRRLL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4LRLLLRRRLLL) (hr.symm ▸ cover4LRLLLRRRLLR)

private def cover4LRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 41) true)
                  (Tree.split
                    (Tree.witness (-192 / 169) true)
                    (Tree.witness (96 / 59) false)))
                (Tree.witness (-8 / 7) true))
              (Tree.witness (-96 / 83) true))
            (Tree.witness (-50000000 / 18699419) false)))
        (Tree.split
          (Tree.witness (-64 / 53) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.witness (-23 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (-50000000 / 38852541) true))))))
      (Tree.witness (-50000000 / 38852541) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 41) true)
        (Tree.witness (-71 / 192) true))
      (Tree.witness (-50000000 / 38852541) true)))

private theorem cover4LRLLLRRRLR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover4LRLLLRRRLRTree (by decide +kernel)


private theorem cover4LRLLLRRRL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4LRLLLRRRLL) (hr.symm ▸ cover4LRLLLRRRLR)

private def cover4LRLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 13) true)
      (Tree.split
        (Tree.witness (17 / 32) false)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (97 / 192) false)
                  (Tree.witness (96 / 13) true))
                (Tree.witness (33 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (49 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-192 / 175) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (101 / 192) false))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (96 / 17) true))
      (Tree.split
        (Tree.witness (25 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25 / 48) false)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover4LRLLLRRRRL : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover4LRLLLRRRRLTree (by decide +kernel)

private def cover4LRLLLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 19) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 2) false)
                  (Tree.witness (-192 / 163) true))
                (Tree.witness (23 / 48) false))
              (Tree.witness (48 / 29) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (97 / 192) false)
                  (Tree.split
                    (Tree.witness (8 / 5) false)
                    (Tree.witness (-50000000 / 18699419) false)))
                (Tree.witness (23 / 48) false))
              (Tree.witness (8 / 5) false))
            (Tree.split
              (Tree.witness (47 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 9) true)
                    (Tree.witness (17 / 32) false))
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (48 / 29) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (48 / 31) false))
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (8 / 5) false)
                  (Tree.witness (-192 / 67) false)))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (48 / 31) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 59) false)
                    (Tree.witness (-50000000 / 18699419) false))
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (96 / 59) false)
                  (Tree.witness (-192 / 71) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (11 / 24) false)
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.witness (-96 / 35) false)))))))
      (Tree.split
        (Tree.witness (12 / 7) false)
        (Tree.split
          (Tree.witness (8 / 5) false)
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.split
              (Tree.witness (83 / 192) false)
              (Tree.witness (48 / 31) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 41) false)
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.witness (-77 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (96 / 65) false))
              (Tree.witness (-5 / 12) true)))))
      (Tree.witness (8 / 5) false)))

private theorem cover4LRLLLRRRRRLL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4LRLLLRRRRRLLTree (by decide +kernel)

private def cover4LRLLLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 96) false)
              (Tree.witness (192 / 125) false))
            (Tree.witness (49 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (23 / 48) false)))
            (Tree.witness (31 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (89 / 192) false)
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true)))
      (Tree.split
        (Tree.witness (91 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 127) false)
            (Tree.witness (89 / 192) false))
          (Tree.witness (29 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 161) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (64 / 43) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (1 / 2) false))
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.witness (-64 / 49) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (192 / 131) false)))
            (Tree.witness (-50000000 / 38852541) true))))
      (Tree.witness (16 / 11) false)))

private theorem cover4LRLLLRRRRRLR : Exterior false true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4LRLLLRRRRRLRTree (by decide +kernel)


private theorem cover4LRLLLRRRRRL : Exterior false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover4LRLLLRRRRRLL) (hr.symm ▸ cover4LRLLLRRRRRLR)

private def cover4LRLLLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (95 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 39) false)
                  (Tree.witness (-8 / 7) true))
                (Tree.witness (-32 / 27) true))
              (Tree.witness (192 / 119) false)))
          (Tree.split
            (Tree.witness (23 / 48) false)
            (Tree.split
              (Tree.witness (-192 / 169) true)
              (Tree.witness (31 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) false)
              (Tree.witness (89 / 192) false))
            (Tree.split
              (Tree.witness (-96 / 85) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 2) false)
                  (Tree.witness (-8 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.witness (31 / 64) false))
                  (Tree.witness (-96 / 83) true)))))
          (Tree.witness (-8 / 7) true)))
      (Tree.witness (-64 / 23) false))
    (Tree.split
      (Tree.witness (91 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 24) false)
                (Tree.witness (-192 / 67) false))
              (Tree.witness (41 / 96) false)))
          (Tree.witness (43 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.witness (27 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (85 / 192) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (5 / 12) false)))
          (Tree.witness (7 / 16) false)))))

private theorem cover4LRLLLRRRRRRLL : Exterior false true true (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover4LRLLLRRRRRRLLTree (by decide +kernel)

private def cover4LRLLLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (48 / 31) false))
            (Tree.witness (-19 / 48) true)))
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.witness (-13 / 32) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 127) false)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.witness (-83 / 192) true)))
        (Tree.witness (-5 / 12) true)))
    (Tree.split
      (Tree.witness (8 / 5) false)
      (Tree.split
        (Tree.witness (96 / 65) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.witness (192 / 121) false))
            (Tree.witness (-11 / 24) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 125) false)
                  (Tree.split
                    (Tree.witness (-27 / 64) true)
                    (Tree.witness (-50000000 / 38852541) true)))
                (Tree.witness (-41 / 96) true))
              (Tree.witness (85 / 192) false))
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (48 / 31) false)))))))

private theorem cover4LRLLLRRRRRRLR : Exterior false true true (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover4LRLLLRRRRRRLRTree (by decide +kernel)


private theorem cover4LRLLLRRRRRRL : Exterior false true true (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover4LRLLLRRRRRRLL) (hr.symm ▸ cover4LRLLLRRRRRRLR)

private def cover4LRLLLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-6 / 5) true)
      (Tree.witness (29 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.witness (-71 / 192) true))
            (Tree.split
              (Tree.witness (-192 / 161) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-37 / 96) true))
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.witness (-50000000 / 38852541) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (11 / 24) false)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (-50000000 / 38852541) true)))
                (Tree.witness (7 / 16) false))
              (Tree.witness (16 / 11) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (41 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 131) false)
                  (Tree.witness (-64 / 49) true))
                (Tree.witness (32 / 21) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (41 / 96) false))
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.witness (64 / 43) false)))
            (Tree.split
              (Tree.witness (85 / 192) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (-96 / 73) true))))))))))

private theorem cover4LRLLLRRRRRRR : Exterior false true true (⟨(-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4LRLLLRRRRRRRTree (by decide +kernel)


private theorem cover4LRLLLRRRRRR : Exterior false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover4LRLLLRRRRRRL) (hr.symm ▸ cover4LRLLLRRRRRRR)


private theorem cover4LRLLLRRRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4LRLLLRRRRRL) (hr.symm ▸ cover4LRLLLRRRRRR)


private theorem cover4LRLLLRRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4LRLLLRRRRL) (hr.symm ▸ cover4LRLLLRRRRR)


private theorem cover4LRLLLRRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4LRLLLRRRL) (hr.symm ▸ cover4LRLLLRRRR)


private theorem cover4LRLLLRR : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4LRLLLRRL) (hr.symm ▸ cover4LRLLLRRR)

public theorem cover4LRLLLRR_checked : Exterior false true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover4LRLLLRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-8 / 3) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-8 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))))))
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
          (Tree.witness (-50000000 / 18699419) true))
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
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRRLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))))))
          (Tree.witness (-50000000 / 18699419) true))))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 18699419) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRRRTree : Tree :=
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
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.witness (-8 / 3) true))
          (Tree.witness (-50000000 / 18699419) true))))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 18699419) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 18699419) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRRR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-47 / 256), (-101 / 256), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRL_checked : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRRLTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true)))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-60607241 / 100000000) true)))))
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
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRRRTree : Tree :=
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
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (-60607241 / 100000000) true))
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (-60607241 / 100000000) true)))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false))))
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
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLRLTree : Tree :=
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
          (Tree.split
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
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true)))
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
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true)))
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
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (-39 / 64) true)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.witness (-60607241 / 100000000) true)))))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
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
                  (Tree.witness (25000000 / 5300587) true)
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
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (192 / 41) true)
                                (Tree.witness (-50000000 / 38852541) false))
                              (Tree.witness (25000000 / 5300587) true))
                            (Tree.witness (-60607241 / 100000000) true))))
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLLLTree : Tree :=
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
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-192 / 149) false)))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-48 / 37) false)))))
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-48 / 37) false))))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (192 / 41) true)))))
              (Tree.witness (-192 / 149) false)))))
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-192 / 149) false)))))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-48 / 37) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.split
                            (Tree.witness (-48 / 37) false)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-192 / 149) false))
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-48 / 37) false)))))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-192 / 149) false))
                      (Tree.witness (192 / 41) true)))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-50000000 / 38852541) false))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-59 / 96) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-59 / 96) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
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
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-17 / 64) true))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (-39 / 64) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-59 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (269 / 512), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (269 / 512), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (269 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (269 / 512), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-39 / 64) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true)))
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (-59 / 96) true)))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true))))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-39 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true)))))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true)))))
    (Tree.witness (-59 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-59 / 96) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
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
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-59 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRLTree : Tree :=
  (Tree.witness (-59 / 96) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-59 / 96) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false)))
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
                        (Tree.witness (-59 / 96) true)))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-59 / 96) true))))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))))))
    (Tree.witness (-48 / 37) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-17 / 64) true))
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-59 / 96) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-59 / 96) true)))))
        (Tree.witness (-48 / 37) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-59 / 96) true))
          (Tree.witness (192 / 41) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-59 / 96) true)))
        (Tree.witness (-48 / 37) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLRL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.witness (-17 / 64) true))
        (Tree.split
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
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-17 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true)))))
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
                (Tree.witness (192 / 41) true)
                (Tree.witness (-59 / 96) true))
              (Tree.witness (192 / 41) true))
            (Tree.witness (-59 / 96) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLRR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-179 / 1024), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) 0 = (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.witness (-59 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (69 / 256), (139 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 41) true))))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-48 / 37) false)))))))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-59 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (15679283 / 100000000) false))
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
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-59 / 96) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-59 / 96) true))))
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-59 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRRL : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-381 / 1024), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-381 / 1024), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-59 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (29 / 192) false))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (29 / 192) false))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-59 / 96) true))))))
          (Tree.witness (29 / 192) false))))
    (Tree.split
      (Tree.witness (-59 / 96) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-59 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRRR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-381 / 1024), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-381 / 1024), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) 1 = (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-381 / 1024), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) 1 = (⟨(-179 / 1024), (-89 / 512), (-381 / 1024), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-179 / 1024), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) 0 = (⟨(-179 / 1024), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (307 / 512), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (307 / 512), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRRTree : Tree :=
  (Tree.witness (-48 / 37) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (269 / 512), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (269 / 512), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))))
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
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (29 / 192) false))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRRRTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-59 / 96) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (153 / 256), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.witness (-48 / 37) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (135 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (135 / 256), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRRTree : Tree :=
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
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
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (-59 / 96) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-48 / 37) false)
                              (Tree.witness (-59 / 96) true))
                            (Tree.witness (192 / 41) true)))
                        (Tree.witness (-48 / 37) false))
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-59 / 96) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (192 / 41) true)
                                  (Tree.witness (-59 / 96) true))
                                (Tree.witness (-59 / 96) true))
                              (Tree.witness (-59 / 96) true))))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRLL

end CFM.Six.PhaseCover
