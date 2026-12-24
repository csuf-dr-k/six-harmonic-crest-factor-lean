module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4RRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 48) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (9 / 16) false)
                        (Tree.witness (-23 / 64) true))
                      (Tree.witness (33 / 64) false)))
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (101 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (1 / 2) false))
                    (Tree.witness (-96 / 91) true))
                  (Tree.witness (-1) true)))))
          (Tree.split
            (Tree.witness (-64 / 61) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 48) true)
                      (Tree.witness (64 / 31) false))
                    (Tree.witness (-71 / 192) true))
                  (Tree.split
                    (Tree.witness (-48 / 47) true)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (64 / 33) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 187) true)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (64 / 31) false)))
                  (Tree.witness (-1) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.split
                    (Tree.witness (-16 / 15) true)
                    (Tree.witness (-71 / 192) true)))
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (-64 / 63) true))))))
        (Tree.witness (-64 / 63) true))
      (Tree.witness (-48 / 47) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 41) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) false)
            (Tree.witness (-73 / 192) true)))
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 179) true)
            (Tree.split
              (Tree.witness (-192 / 181) true)
              (Tree.witness (-50000000 / 18699419) false)))
          (Tree.witness (-192 / 167) true))
        (Tree.witness (-50000000 / 18699419) false))))

private theorem cover4RRLLLLLLL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4RRLLLLLLLTree (by decide +kernel)

private def cover4RRLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (101 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 95) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 17) false)
                (Tree.split
                  (Tree.witness (47 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 49) false)
                      (Tree.witness (-77 / 192) true))
                    (Tree.witness (47 / 96) false))))
              (Tree.split
                (Tree.witness (24 / 13) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 185) true)
                    (Tree.witness (31 / 64) false))
                  (Tree.split
                    (Tree.witness (-16 / 15) true)
                    (Tree.witness (64 / 33) false))))))
          (Tree.witness (192 / 97) false)))
      (Tree.split
        (Tree.witness (33 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (49 / 96) false)
                  (Tree.witness (64 / 33) false))
                (Tree.witness (17 / 32) false))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 96) false)
                  (Tree.split
                    (Tree.witness (-192 / 179) true)
                    (Tree.witness (31 / 64) false)))
                (Tree.witness (97 / 192) false))
              (Tree.witness (-192 / 185) true)))
          (Tree.split
            (Tree.witness (64 / 33) false)
            (Tree.witness (23 / 48) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 15) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 2) false)
                  (Tree.split
                    (Tree.witness (-192 / 187) true)
                    (Tree.witness (31 / 64) false)))
                (Tree.witness (-1) true))
              (Tree.witness (-96 / 95) true)))
          (Tree.witness (48 / 25) false))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 17) false)
                (Tree.witness (-192 / 185) true))
              (Tree.witness (-192 / 181) true)))
          (Tree.witness (2) false)))
      (Tree.witness (-96 / 95) true)))

private theorem cover4RRLLLLLLRL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover4RRLLLLLLRLTree (by decide +kernel)

private def cover4RRLLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (89 / 192) false)
          (Tree.witness (-91 / 192) true))
        (Tree.witness (27 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 57) true)
                  (Tree.witness (29 / 64) false))
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.witness (31 / 64) false)))))
          (Tree.witness (-15 / 32) true))
        (Tree.witness (85 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 32) false)
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.witness (41 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (89 / 192) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.witness (11 / 24) false)))
              (Tree.witness (31 / 64) false))
            (Tree.witness (-192 / 173) true))
          (Tree.witness (-50000000 / 18699419) false))
        (Tree.witness (43 / 96) false))))

private theorem cover4RRLLLLLLRRL : Exterior false true true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover4RRLLLLLLRRLTree (by decide +kernel)

private def cover4RRLLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (91 / 192) false)
              (Tree.split
                (Tree.witness (-5 / 12) true)
                (Tree.witness (29 / 64) false)))
            (Tree.split
              (Tree.witness (23 / 48) false)
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.witness (11 / 24) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 91) true)
                (Tree.witness (15 / 32) false))
              (Tree.split
                (Tree.witness (-64 / 61) true)
                (Tree.split
                  (Tree.witness (-192 / 181) true)
                  (Tree.witness (-85 / 192) true))))
            (Tree.witness (-192 / 187) true)))
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (11 / 24) false)
                  (Tree.witness (-50000000 / 18699419) false)))
              (Tree.witness (-48 / 41) true)))))
      (Tree.witness (11 / 24) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-27 / 64) true)
            (Tree.witness (-192 / 173) true))
          (Tree.witness (-96 / 85) true))
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.witness (-8 / 7) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (89 / 192) false)
            (Tree.split
              (Tree.witness (85 / 192) false)
              (Tree.witness (192 / 109) false)))
          (Tree.split
            (Tree.witness (24 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.witness (85 / 192) false))
              (Tree.witness (192 / 107) false))))
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (85 / 192) false)
                  (Tree.witness (-33 / 64) true))
                (Tree.witness (13 / 32) false))
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.witness (5 / 12) false))))))))

private theorem cover4RRLLLLLLRRRL : Exterior false true true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4RRLLLLLLRRRLTree (by decide +kernel)

private def cover4RRLLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 63) true)
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.witness (11 / 24) false))
    (Tree.split
      (Tree.witness (-96 / 85) true)
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 48) false)
          (Tree.witness (-64 / 61) true))
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 16) false)
            (Tree.witness (7 / 16) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 57) true)
                (Tree.witness (79 / 192) false))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (41 / 96) false)))
            (Tree.witness (-192 / 173) true))))))

private theorem cover4RRLLLLLLRRRR : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4RRLLLLLLRRRRTree (by decide +kernel)


private theorem cover4RRLLLLLLRRR : Exterior false true true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRLLLLLLRRRL) (hr.symm ▸ cover4RRLLLLLLRRRR)


private theorem cover4RRLLLLLLRR : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4RRLLLLLLRRL) (hr.symm ▸ cover4RRLLLLLLRRR)


private theorem cover4RRLLLLLLR : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RRLLLLLLRL) (hr.symm ▸ cover4RRLLLLLLRR)


private theorem cover4RRLLLLLL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RRLLLLLLL) (hr.symm ▸ cover4RRLLLLLLR)

private def cover4RRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.split
                    (Tree.witness (-64 / 63) true)
                    (Tree.witness (-35 / 96) true))))
              (Tree.witness (-3 / 8) true)))
          (Tree.witness (-73 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 63) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 47) true)
                    (Tree.witness (-65 / 192) true))
                  (Tree.witness (-64 / 63) true))
                (Tree.witness (-192 / 191) true))
              (Tree.witness (-64 / 59) true)))
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.witness (-96 / 95) true)
                    (Tree.witness (-71 / 192) true))))
              (Tree.witness (-71 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 63) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 17) false)
                  (Tree.witness (-192 / 191) true))
                (Tree.witness (-64 / 63) true))
              (Tree.witness (-12 / 11) true)))
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.witness (-1 / 48) false)
              (Tree.witness (-37 / 96) true))))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-64 / 63) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 191) true)
                    (Tree.witness (-3 / 8) true))
                  (Tree.witness (-64 / 63) true))
                (Tree.witness (-1 / 96) false))
              (Tree.witness (-16 / 15) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 48) true)
        (Tree.split
          (Tree.witness (-192 / 163) true)
          (Tree.witness (-37 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 41) true)
          (Tree.witness (-77 / 192) true))
        (Tree.witness (-50000000 / 38852541) true))))

private theorem cover4RRLLLLLRL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4RRLLLLLRLTree (by decide +kernel)

private def cover4RRLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (12 / 7) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 101) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 95) true)
                  (Tree.witness (96 / 13) true))
                (Tree.witness (48 / 7) true)))
            (Tree.split
              (Tree.witness (192 / 101) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (32 / 17) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 13) false)
                    (Tree.split
                      (Tree.witness (-3 / 8) true)
                      (Tree.witness (-192 / 181) true)))
                  (Tree.witness (192 / 103) false))
                (Tree.witness (96 / 55) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 185) true)
                  (Tree.witness (101 / 192) false))
                (Tree.split
                  (Tree.witness (-96 / 89) true)
                  (Tree.witness (16 / 9) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 187) true)
                  (Tree.witness (192 / 103) false))
                (Tree.split
                  (Tree.witness (-16 / 15) true)
                  (Tree.witness (24 / 13) false)))
              (Tree.witness (-192 / 181) true))))
        (Tree.witness (24 / 13) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 31) true)
            (Tree.split
              (Tree.witness (96 / 55) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 5) true)
                    (Tree.witness (-192 / 181) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (96 / 55) false))
                (Tree.witness (-13 / 32) true)))
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 15) true)
                  (Tree.witness (64 / 37) false))
                (Tree.witness (-25 / 64) true)))))
        (Tree.witness (192 / 109) false))))

private theorem cover4RRLLLLLRRLL : Exterior false true true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover4RRLLLLLRRLLTree (by decide +kernel)

private def cover4RRLLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 113) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 91) true)
        (Tree.witness (24 / 13) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 55) false)
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.split
                  (Tree.witness (-12 / 11) true)
                  (Tree.witness (16 / 9) false))))
            (Tree.split
              (Tree.witness (16 / 9) false)
              (Tree.witness (-192 / 179) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 181) true)
                  (Tree.witness (96 / 53) false))
                (Tree.witness (-13 / 32) true))
              (Tree.split
                (Tree.witness (-96 / 91) true)
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (48 / 29) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 91) true)
                (Tree.witness (-7 / 192) false))
              (Tree.witness (-192 / 181) true))))
        (Tree.witness (16 / 9) false))))

private theorem cover4RRLLLLLRRLR : Exterior false true true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover4RRLLLLLRRLRTree (by decide +kernel)


private theorem cover4RRLLLLLRRL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RRLLLLLRRLL) (hr.symm ▸ cover4RRLLLLLRRLR)

private def cover4RRLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.witness (96 / 53) false)
          (Tree.witness (-1 / 2) true)))
      (Tree.witness (-11 / 24) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.split
                    (Tree.witness (64 / 37) false)
                    (Tree.witness (-85 / 192) true)))
                (Tree.witness (-41 / 96) true))
              (Tree.split
                (Tree.witness (-192 / 167) true)
                (Tree.split
                  (Tree.witness (-19 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 19) false)
                      (Tree.witness (-48 / 43) true))
                    (Tree.witness (-27 / 64) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 169) true)
                (Tree.witness (-79 / 192) true))
              (Tree.witness (-32 / 29) true)))
          (Tree.witness (-96 / 35) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 55) false)
              (Tree.split
                (Tree.witness (29 / 64) false)
                (Tree.witness (32 / 19) false)))
            (Tree.split
              (Tree.witness (12 / 7) false)
              (Tree.split
                (Tree.witness (23 / 48) false)
                (Tree.witness (96 / 59) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.split
                (Tree.witness (27 / 64) false)
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (5 / 12) false))))
            (Tree.split
              (Tree.witness (-15 / 32) true)
              (Tree.split
                (Tree.witness (7 / 16) false)
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.split
                    (Tree.witness (85 / 192) false)
                    (Tree.witness (-95 / 192) true))))))))
      (Tree.split
        (Tree.witness (-13 / 32) true)
        (Tree.split
          (Tree.witness (64 / 39) false)
          (Tree.witness (-15 / 32) true)))))

private theorem cover4RRLLLLLRRRL : Exterior false true true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover4RRLLLLLRRRLTree (by decide +kernel)

private def cover4RRLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 169) true)
                (Tree.witness (-83 / 192) true)))
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (-192 / 173) true)))
          (Tree.witness (-43 / 96) true))
        (Tree.split
          (Tree.witness (96 / 53) false)
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 107) false)
                    (Tree.witness (-101 / 192) true)))
                (Tree.witness (-31 / 64) true))))))
      (Tree.split
        (Tree.witness (-83 / 192) true)
        (Tree.split
          (Tree.witness (96 / 55) false)
          (Tree.witness (-95 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 55) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 113) false)
              (Tree.witness (-8 / 7) true))
            (Tree.witness (-192 / 167) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 79) true)
                  (Tree.witness (27 / 64) false))
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.split
                    (Tree.witness (64 / 37) false)
                    (Tree.witness (-33 / 64) true))))
              (Tree.witness (-16 / 13) true))
            (Tree.witness (-192 / 155) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.split
          (Tree.witness (96 / 59) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (192 / 115) false)
                    (Tree.witness (-1 / 2) true)))
                (Tree.witness (-31 / 64) true)))
            (Tree.split
              (Tree.witness (-11 / 24) true)
              (Tree.witness (-50000000 / 38852541) true)))))))

private theorem cover4RRLLLLLRRRR : Exterior false true true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover4RRLLLLLRRRRTree (by decide +kernel)


private theorem cover4RRLLLLLRRR : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4RRLLLLLRRRL) (hr.symm ▸ cover4RRLLLLLRRRR)


private theorem cover4RRLLLLLRR : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RRLLLLLRRL) (hr.symm ▸ cover4RRLLLLLRRR)


private theorem cover4RRLLLLLR : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RRLLLLLRL) (hr.symm ▸ cover4RRLLLLLRR)


private theorem cover4RRLLLLL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRLLLLLL) (hr.symm ▸ cover4RRLLLLLR)

private def cover4RRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 179) true)
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 24) false)
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 24) false)
            (Tree.split
              (Tree.witness (-64 / 55) true)
              (Tree.witness (7 / 16) false)))
          (Tree.split
            (Tree.witness (85 / 192) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (41 / 96) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 185) true)
              (Tree.witness (43 / 96) false))
            (Tree.witness (-48 / 43) true))
          (Tree.witness (-192 / 181) true)))))

private theorem cover4RRLLLLRL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover4RRLLLLRLTree (by decide +kernel)

private def cover4RRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 63) true)
          (Tree.split
            (Tree.witness (-32 / 31) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 31) true)
                    (Tree.witness (-23 / 64) true))
                  (Tree.witness (-96 / 89) true))
                (Tree.witness (-32 / 31) true))
              (Tree.witness (-192 / 175) true))))
        (Tree.witness (-96 / 91) true))
      (Tree.witness (-50000000 / 38852541) true))
    (Tree.witness (-50000000 / 38852541) true))

private theorem cover4RRLLLLRRL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4RRLLLLRRLTree (by decide +kernel)

private def cover4RRLLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (53 / 96) false)
                (Tree.witness (192 / 29) true))
              (Tree.witness (-32 / 31) true))
            (Tree.witness (-1) true))
          (Tree.witness (-12 / 11) true))
        (Tree.split
          (Tree.witness (6) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 109) false)
              (Tree.witness (47 / 96) false))
            (Tree.split
              (Tree.witness (64 / 37) false)
              (Tree.witness (-24 / 23) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 95) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-48 / 47) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 59) true)
                  (Tree.witness (192 / 35) true))
                (Tree.witness (-71 / 192) true))
              (Tree.split
                (Tree.witness (-96 / 85) true)
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 15) true)
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-19 / 48) true)
                      (Tree.witness (-192 / 175) true)))))
              (Tree.witness (-192 / 175) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 113) false)
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 185) true)
        (Tree.witness (101 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-48 / 43) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 179) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-192 / 169) true))
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.witness (192 / 43) true))))

private theorem cover4RRLLLLRRRLL : Exterior false true true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover4RRLLLLRRRLLTree (by decide +kernel)

private def cover4RRLLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 191) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-64 / 63) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-16 / 15) true))))
              (Tree.witness (-192 / 187) true))
            (Tree.witness (-192 / 191) true))
          (Tree.witness (-16 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (192 / 113) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 113) false)
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.split
                  (Tree.witness (-192 / 179) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (12 / 7) false)
              (Tree.witness (-64 / 61) true))))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-1) true))
          (Tree.witness (-96 / 89) true)))))

private theorem cover4RRLLLLRRRLR : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover4RRLLLLRRRLRTree (by decide +kernel)


private theorem cover4RRLLLLRRRL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RRLLLLRRRLL) (hr.symm ▸ cover4RRLLLLRRRLR)

private def cover4RRLLLLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 163) true)
    (Tree.split
      (Tree.split
        (Tree.witness (31 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (89 / 192) false)
            (Tree.split
              (Tree.witness (-32 / 29) true)
              (Tree.witness (31 / 64) false)))
          (Tree.witness (-32 / 29) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (27 / 64) false)
            (Tree.split
              (Tree.witness (-192 / 67) false)
              (Tree.witness (5 / 12) false)))
          (Tree.witness (85 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (83 / 192) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (83 / 192) false)))
          (Tree.witness (-50000000 / 38852541) true)))))

private theorem cover4RRLLLLRRRRLLL : Exterior false true true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover4RRLLLLRRRRLLLTree (by decide +kernel)

private def cover4RRLLLLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 41) true)
            (Tree.witness (-41 / 96) true))
          (Tree.witness (-32 / 27) true))
        (Tree.witness (-50000000 / 38852541) true))
      (Tree.witness (-50000000 / 38852541) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (8 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-32 / 27) true))
              (Tree.witness (31 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-5 / 12) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 167) true)
              (Tree.witness (192 / 113) false))
            (Tree.witness (48 / 31) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (96 / 59) false))
            (Tree.split
              (Tree.witness (-48 / 41) true)
              (Tree.witness (192 / 119) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 96) true)
              (Tree.witness (64 / 43) false))
            (Tree.witness (-15 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (29 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (3 / 2) false)
                    (Tree.witness (27 / 64) false))
                  (Tree.witness (-50000000 / 38852541) true))))
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.witness (192 / 133) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (-15 / 32) true)))
            (Tree.witness (-89 / 192) true))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (32 / 21) false)
                (Tree.witness (-50000000 / 38852541) true))))))))

private theorem cover4RRLLLLRRRRLLR : Exterior false true true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover4RRLLLLRRRRLLRTree (by decide +kernel)


private theorem cover4RRLLLLRRRRLL : Exterior false true true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRLLLLRRRRLLL) (hr.symm ▸ cover4RRLLLLRRRRLLR)

private def cover4RRLLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.witness (15 / 32) false)
        (Tree.witness (-96 / 79) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 7) true)
                (Tree.witness (11 / 24) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.witness (15 / 32) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 57) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) true))))
            (Tree.witness (-96 / 83) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 77) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (192 / 131) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 24) true)
                      (Tree.witness (-50000000 / 38852541) true))
                    (Tree.witness (-50000000 / 38852541) true)))))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true)))))

private theorem cover4RRLLLLRRRRLR : Exterior false true true (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4RRLLLLRRRRLRTree (by decide +kernel)


private theorem cover4RRLLLLRRRRL : Exterior false true true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRLLLLRRRRLL) (hr.symm ▸ cover4RRLLLLRRRRLR)

private def cover4RRLLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 83) true)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 85) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (48 / 29) false)))
              (Tree.witness (-8 / 7) true))
            (Tree.witness (-96 / 85) true))
          (Tree.witness (-50000000 / 38852541) true))))
    (Tree.witness (-50000000 / 38852541) true))

private theorem cover4RRLLLLRRRRR : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover4RRLLLLRRRRRTree (by decide +kernel)


private theorem cover4RRLLLLRRRR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4RRLLLLRRRRL) (hr.symm ▸ cover4RRLLLLRRRRR)


private theorem cover4RRLLLLRRR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RRLLLLRRRL) (hr.symm ▸ cover4RRLLLLRRRR)


private theorem cover4RRLLLLRR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RRLLLLRRL) (hr.symm ▸ cover4RRLLLLRRR)


private theorem cover4RRLLLLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRLLLLRL) (hr.symm ▸ cover4RRLLLLRR)


private theorem cover4RRLLLL : Exterior false true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRLLLLL) (hr.symm ▸ cover4RRLLLLR)

public theorem cover4RRLLLL_checked : Exterior false true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover4RRLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.witness (-192 / 149) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-192 / 149) false)
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.split
                                (Tree.witness (-1638027 / 6250000) true)
                                (Tree.witness (-60607241 / 100000000) true)))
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
                            (Tree.witness (-192 / 149) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.witness (-1638027 / 6250000) true))))))
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLLTree : Tree :=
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLLTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-192 / 149) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (192 / 41) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-192 / 149) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))))
          (Tree.witness (-192 / 149) false))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRRTree : Tree :=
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
                (Tree.witness (192 / 41) true)
                (Tree.witness (-192 / 149) false)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRRRTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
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
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-50000000 / 38852541) false))))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (192 / 41) true)))))
          (Tree.witness (-50000000 / 38852541) false))))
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
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 64) true))))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-61 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-7 / 24) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (-7 / 24) true)))
            (Tree.witness (-5 / 8) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true))))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-55 / 192) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLRTree : Tree :=
  (Tree.witness (-121 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-119 / 192) true)))
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-61 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-29 / 96) true)))))
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-5 / 16) true))))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.witness (-19 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-19 / 64) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (192 / 43) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-61 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-5 / 16) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.witness (-29 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-19 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLL_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRLL
private def cover5LLRRRRRRRRRRLRLRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (4) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.witness (-67 / 96) true))
                    (Tree.witness (-17 / 24) true)))
                (Tree.witness (192 / 47) true))))
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (192 / 47) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.witness (4) true))
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (-23 / 32) true))))))
          (Tree.witness (96 / 23) true)))
      (Tree.witness (4) true)))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (4) true)
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-67 / 96) true))
      (Tree.witness (-45 / 64) true))
    (Tree.split
      (Tree.witness (4) true)
      (Tree.split
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.witness (192 / 49) true))))
        (Tree.witness (96 / 23) true))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.witness (4) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (192 / 49) true)))
                (Tree.witness (-17 / 24) true))
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-23 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (4) true)
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 49) true)
                      (Tree.witness (-67 / 96) true))
                    (Tree.witness (4) true))))
              (Tree.witness (192 / 47) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (4) true))
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.split
                      (Tree.witness (192 / 49) true)
                      (Tree.witness (-45 / 64) true)))))
              (Tree.witness (4) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-17 / 24) true))
            (Tree.witness (-17 / 24) true)))
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-45 / 64) true)
                    (Tree.witness (192 / 49) true))
                  (Tree.split
                    (Tree.witness (-45 / 64) true)
                    (Tree.split
                      (Tree.witness (-24 / 17) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 49) true)
                          (Tree.witness (-45 / 64) true))
                        (Tree.witness (-45 / 64) true)))))
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-17 / 24) true)))))
    (Tree.split
      (Tree.witness (192 / 47) true)
      (Tree.witness (-139 / 192) true)))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLRRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 cover5LLRRRRRRRRRRLRLRLRRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-45 / 64) true)
        (Tree.split
          (Tree.witness (-35 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.witness (192 / 49) true)))
                (Tree.witness (-137 / 192) true))
              (Tree.witness (-23 / 32) true))
            (Tree.witness (-139 / 192) true))))
      (Tree.witness (-139 / 192) true))
    (Tree.witness (-47 / 64) true))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLRRRLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 1 cover5LLRRRRRRRRRRLRLRLRRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLRRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLRRRLR)

private def cover5LLRRRRRRRRRRLRLRLRRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 49) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.split
              (Tree.split
                (Tree.witness (4) true)
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.split
                    (Tree.witness (-45 / 64) true)
                    (Tree.witness (192 / 49) true))))
              (Tree.witness (192 / 47) true)))
          (Tree.witness (4) true))
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 25) true)
                      (Tree.witness (-11 / 16) true))
                    (Tree.witness (-61 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-45 / 64) true)
                    (Tree.witness (32 / 21) false))
                  (Tree.split
                    (Tree.witness (-67 / 96) true)
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.split
                        (Tree.witness (-31 / 96) true)
                        (Tree.witness (-45 / 64) true))))))
              (Tree.witness (192 / 49) true)))
          (Tree.witness (96 / 25) true))))
    (Tree.witness (192 / 47) true))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLRRRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) 1 cover5LLRRRRRRRRRRLRLRLRRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 49) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (4) true)
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 49) true)
                      (Tree.witness (-17 / 24) true))
                    (Tree.witness (-61 / 192) true))))
              (Tree.witness (192 / 47) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.witness (-5 / 16) true))))
              (Tree.witness (-45 / 64) true)))
          (Tree.witness (96 / 25) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.witness (-17 / 24) true))
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-137 / 192) true))
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (-133 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (96 / 25) true))
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.witness (-5 / 16) true)))
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-137 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (192 / 49) true))
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (96 / 25) true))))))
    (Tree.witness (4) true))

private theorem cover5LLRRRRRRRRRRLRLRLRRLLRRRRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) 1 cover5LLRRRRRRRRRRLRLRLRRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLRRRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLRRRRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLRRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLRRRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLRRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLLRR)

public theorem cover5LLRRRRRRRRRRLRLRLRRLLR_checked : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := cover5LLRRRRRRRRRRLRLRLRRLLR
private def cover7LLRLRRRRLRRRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32 / 23) false)
      (Tree.witness (-47 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 137) false)
              (Tree.witness (-3 / 8) true))
            (Tree.witness (-192 / 133) false))
          (Tree.witness (-192 / 137) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.split
                (Tree.witness (-96 / 67) false)
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-139 / 192) true)
                        (Tree.witness (-71 / 192) true))
                      (Tree.split
                        (Tree.witness (-23 / 32) true)
                        (Tree.witness (-23 / 64) true)))
                    (Tree.witness (-137 / 192) true)))))
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.split
                (Tree.witness (-96 / 67) false)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-23 / 32) true)
                        (Tree.witness (-67 / 192) true))
                      (Tree.witness (-192 / 131) false))
                    (Tree.witness (-96 / 67) false))))))
          (Tree.witness (-24 / 17) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 133) false)
                (Tree.witness (-23 / 32) true))
              (Tree.witness (-73 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 67) false)
                (Tree.witness (-17 / 24) true))
              (Tree.witness (-23 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.witness (-17 / 24) true)))
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (-47 / 64) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (-23 / 32) true))
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (-35 / 48) true)))
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 32) true)
                    (Tree.witness (-17 / 24) true))
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (-35 / 48) true))))
          (Tree.witness (-47 / 64) true)))))

private theorem cover7LLRLRRRRLRRRRLLRLRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 133) false)
    (Tree.split
      (Tree.witness (-16 / 11) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 67) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-143 / 192) true)))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 67) false)
                (Tree.witness (17 / 192) false))
              (Tree.witness (-17 / 48) true)))
          (Tree.witness (-16 / 11) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (-16 / 11) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-139 / 192) true)
                      (Tree.split
                        (Tree.witness (-3 / 4) true)
                        (Tree.split
                          (Tree.witness (-65 / 192) true)
                          (Tree.witness (-143 / 192) true))))
                    (Tree.witness (-143 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-139 / 192) true)
                      (Tree.split
                        (Tree.witness (-3 / 4) true)
                        (Tree.witness (-23 / 64) true)))
                    (Tree.witness (-143 / 192) true))
                  (Tree.witness (-145 / 192) true))))
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-3 / 4) true)
                        (Tree.witness (-1 / 3) true))
                      (Tree.split
                        (Tree.witness (-143 / 192) true)
                        (Tree.witness (-65 / 192) true)))
                    (Tree.witness (-47 / 64) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (-71 / 96) true))
                  (Tree.witness (-73 / 96) true)))))
          (Tree.witness (-64 / 43) false)))))

private theorem cover7LLRLRRRRLRRRRLLRLRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLRR)

public theorem cover7LLRLRRRRLRRRRLLRLR_checked : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (7 / 8), (1), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRRLLRLR

end CFM.Six.PhaseCover
