module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4RRLLLRLLLTree : Tree :=
  (Tree.witness (-192 / 179) true)

private theorem cover4RRLLLRLLL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover4RRLLLRLLLTree (by decide +kernel)

private def cover4RRLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (192 / 101) false))
      (Tree.witness (-1) true))
    (Tree.witness (-1) true))

private theorem cover4RRLLLRLLRL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover4RRLLLRLLRLTree (by decide +kernel)

private def cover4RRLLLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 181) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 57) true)
              (Tree.witness (-89 / 192) true))
            (Tree.witness (-96 / 79) true))
          (Tree.witness (-192 / 173) true))
        (Tree.witness (-96 / 83) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15 / 32) false)
            (Tree.witness (24 / 13) false))
          (Tree.witness (-192 / 185) true))
        (Tree.split
          (Tree.witness (192 / 101) false)
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 96) false)
                (Tree.witness (-33 / 64) true))
              (Tree.witness (79 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.witness (-95 / 192) true))
              (Tree.witness (5 / 12) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 96) true)
                    (Tree.witness (-32 / 29) true))
                  (Tree.split
                    (Tree.witness (-89 / 192) true)
                    (Tree.witness (-7 / 64) false)))
                (Tree.witness (-33 / 64) true))
              (Tree.witness (27 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 41) true)
                (Tree.witness (-1 / 2) true))
              (Tree.witness (83 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 169) true)
              (Tree.split
                (Tree.witness (85 / 192) false)
                (Tree.witness (41 / 96) false)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.split
                  (Tree.witness (5 / 12) false)
                  (Tree.split
                    (Tree.witness (-97 / 192) true)
                    (Tree.witness (-50000000 / 38852541) true))))))))))

private theorem cover4RRLLLRLLRRLLL : Exterior false true true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover4RRLLLRLLRRLLLTree (by decide +kernel)

private def cover4RRLLLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 55) true)
    (Tree.split
      (Tree.witness (16 / 9) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.witness (79 / 192) false))
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.split
                (Tree.witness (32 / 17) false)
                (Tree.witness (-17 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 83) true)
              (Tree.witness (83 / 192) false))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-192 / 163) true)
                (Tree.witness (-97 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 79) true)
              (Tree.split
                (Tree.witness (48 / 25) false)
                (Tree.witness (-49 / 96) true)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (64 / 37) false)))
          (Tree.witness (-6 / 5) true)))))

private theorem cover4RRLLLRLLRRLLR : Exterior false true true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover4RRLLLRLLRRLLRTree (by decide +kernel)


private theorem cover4RRLLLRLLRRLL : Exterior false true true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRLLLRLLRRLLL) (hr.symm ▸ cover4RRLLLRLLRRLLR)

private def cover4RRLLLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 185) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 59) true)
                (Tree.witness (5 / 12) false))
              (Tree.witness (-192 / 167) true))
            (Tree.witness (-192 / 185) true))
          (Tree.witness (-64 / 59) true))))
    (Tree.witness (-64 / 57) true))

private theorem cover4RRLLLRLLRRLR : Exterior false true true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover4RRLLLRLLRRLRTree (by decide +kernel)


private theorem cover4RRLLLRLLRRL : Exterior false true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRLLLRLLRRLL) (hr.symm ▸ cover4RRLLLRLLRRLR)

private def cover4RRLLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 43) true)
        (Tree.split
          (Tree.witness (32 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 48) false)
                    (Tree.split
                      (Tree.witness (-1 / 2) true)
                      (Tree.witness (-1 / 8) false)))
                  (Tree.split
                    (Tree.witness (192 / 101) false)
                    (Tree.witness (-97 / 192) true)))
                (Tree.split
                  (Tree.witness (-32 / 27) true)
                  (Tree.split
                    (Tree.witness (96 / 49) false)
                    (Tree.split
                      (Tree.witness (-97 / 192) true)
                      (Tree.split
                        (Tree.witness (-97 / 192) true)
                        (Tree.split
                          (Tree.witness (-1 / 8) false)
                          (Tree.witness (-192 / 161) true)))))))
              (Tree.split
                (Tree.witness (-1 / 8) false)
                (Tree.witness (-192 / 167) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 192) false)
                  (Tree.split
                    (Tree.witness (192 / 95) false)
                    (Tree.witness (-13 / 96) false)))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (192 / 103) false)))
              (Tree.witness (-23 / 192) false)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.witness (-32 / 29) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (16 / 9) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (32 / 17) false)))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (64 / 33) false))
                (Tree.witness (-32 / 27) true))
              (Tree.witness (-50000000 / 38852541) true))))))
    (Tree.witness (-16 / 15) true))

private theorem cover4RRLLLRLLRRR : Exterior false true true (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover4RRLLLRLLRRRTree (by decide +kernel)


private theorem cover4RRLLLRLLRR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4RRLLLRLLRRL) (hr.symm ▸ cover4RRLLLRLLRRR)


private theorem cover4RRLLLRLLR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RRLLLRLLRL) (hr.symm ▸ cover4RRLLLRLLRR)


private theorem cover4RRLLLRLL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RRLLLRLLL) (hr.symm ▸ cover4RRLLLRLLR)

private def cover4RRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 32) false)
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (-5 / 192) false))
      (Tree.witness (-50000000 / 38852541) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 9) false)
          (Tree.split
            (Tree.witness (-192 / 191) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 96) false)
                    (Tree.witness (-192 / 191) true))
                  (Tree.witness (-192 / 187) true))
                (Tree.witness (-192 / 179) true))
              (Tree.witness (96 / 53) false))))
        (Tree.witness (192 / 113) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 163) true)
              (Tree.split
                (Tree.witness (192 / 103) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.split
                          (Tree.witness (-192 / 163) true)
                          (Tree.witness (-97 / 192) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.witness (12 / 7) false))))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.witness (64 / 35) false))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.witness (64 / 35) false)))
                    (Tree.witness (-50000000 / 38852541) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 16) true)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-13 / 192) false))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.split
                (Tree.witness (16 / 9) false)
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.split
                    (Tree.witness (-31 / 64) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.witness (-31 / 64) true)))))))
          (Tree.split
            (Tree.witness (-64 / 55) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.witness (-50000000 / 38852541) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (96 / 49) false)
                (Tree.witness (-16 / 13) true)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (48 / 29) false)))
          (Tree.witness (-50000000 / 38852541) true)))))

private theorem cover4RRLLLRLR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover4RRLLLRLRTree (by decide +kernel)


private theorem cover4RRLLLRL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRLLLRLL) (hr.symm ▸ cover4RRLLLRLR)

private def cover4RRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-32 / 31) true)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.witness (-192 / 185) true)
        (Tree.witness (-50000000 / 38852541) true))))

private theorem cover4RRLLLRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover4RRLLLRRTree (by decide +kernel)


private theorem cover4RRLLLR : Exterior false true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRLLLRL) (hr.symm ▸ cover4RRLLLRR)

public theorem cover4RRLLLR_checked : Exterior false true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover4RRLLLR
private def cover5LLRRRRRLLLRLRRLLLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-115 / 192) true))
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-29 / 48) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-109 / 192) true)
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (96 / 19) true)))
                    (Tree.witness (-19 / 32) true))
                  (Tree.witness (-113 / 192) true))
                (Tree.witness (-19 / 32) true))
              (Tree.witness (-59 / 192) true))))
        (Tree.witness (192 / 37) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.witness (-19 / 32) true))
                  (Tree.witness (-7 / 12) true))
                (Tree.witness (-113 / 192) true))
              (Tree.witness (-29 / 96) true)))
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (-37 / 64) true))
                (Tree.witness (-7 / 12) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-115 / 192) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRLLLRLRRLLLRRRRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRRRRRRL
private def cover5LLRRRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 39) false)
        (Tree.split
          (Tree.split
            (Tree.witness (6) true)
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 31) true)
          (Tree.split
            (Tree.witness (6) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (64 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (6) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (96 / 17) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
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
                      (Tree.witness (64 / 11) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-21 / 32) true))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (192 / 35) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 35) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (16 / 3) true)))
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-65 / 96) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLRLLRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 cover5LLRRRRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 29) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 35) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 125) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (64 / 43) false)))
        (Tree.witness (32 / 19) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (96 / 65) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (192 / 37) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (192 / 121) false)))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 31) false)
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (64 / 11) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (96 / 61) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (96 / 61) false)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (32 / 23) false))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (3 / 2) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (192 / 121) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 125) false)))
              (Tree.witness (-64 / 49) false))))
        (Tree.split
          (Tree.witness (192 / 119) false)
          (Tree.split
            (Tree.split
              (Tree.witness (8 / 5) false)
              (Tree.witness (-192 / 145) false))
            (Tree.witness (96 / 61) false))))))

private theorem cover5LLRRRRRLRLLRRRLLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (-1 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (-1 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 11) true)
    (Tree.split
      (Tree.witness (192 / 35) true)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 2) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (-45 / 64) true))
                  (Tree.witness (192 / 127) false))))
            (Tree.witness (16 / 3) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLLRRRLLR : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 8), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 8), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLRRRLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-1 / 4), (-1 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-1 / 8), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLLRRRLLR)

private def cover5LLRRRRRLRLLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (64 / 11) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (64 / 41) false)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLLRRRLRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 4), (3 / 8), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 4), (3 / 8), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLLRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 17) true)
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
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-11 / 16) true))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-43 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (8 / 5) false))))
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
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLLRRRLRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (3 / 4), (7 / 8), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (3 / 4), (7 / 8), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLLRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (8 / 5) false))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (48 / 31) false))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (29 / 192) false))))))

private theorem cover5LLRRRRRLRLLRRRLRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (7 / 8), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (7 / 8), (1), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLRRRLRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (3 / 4), (7 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (7 / 8), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLLRRRLRLRL) (hr.symm ▸ cover5LLRRRRRLRLLRRRLRLRR)


private theorem cover5LLRRRRRLRLLRRRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 4), (3 / 8), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (3 / 8), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLLRRRLRLR)

private def cover5LLRRRRRLRLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (16 / 3) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 37) true)
          (Tree.witness (-137 / 192) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-133 / 192) true))
            (Tree.witness (-17 / 24) true))
          (Tree.witness (-23 / 32) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLLRRRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLRRRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (-1 / 8), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 8), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLLRRRLRR)


private theorem cover5LLRRRRRLRLLRRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLLRRRLR)

private def cover5LLRRRRRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 113) false)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 39) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 59) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 59) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 61) false)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (64 / 39) false))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (32 / 7) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLLRRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLLRRRR)


private theorem cover5LLRRRRRLRLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLLRRR)


private theorem cover5LLRRRRRLRLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLLRR)

public theorem cover5LLRRRRRLRLLR_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRLRLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (1 / 4), (65 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-99 / 256), (-791 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-99 / 256), (-791 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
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
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.witness (15679283 / 100000000) false))))))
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
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.split
                                (Tree.witness (15679283 / 100000000) false)
                                (Tree.witness (-50000000 / 38852541) false)))))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-192 / 149) false)))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))))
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
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-192 / 149) false))
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLRR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-99 / 256), (-791 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-791 / 2048), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRRTree : Tree :=
  (Tree.split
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
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-192 / 149) false))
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
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 38852541) false)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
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
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRLRTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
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
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (65 / 256), (261 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRRTree : Tree :=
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
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (591 / 1024), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (591 / 1024), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (525 / 1024), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLL_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-59 / 96) true)))
          (Tree.witness (-48 / 37) false))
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
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-59 / 96) true))))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-59 / 96) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-119 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRLTree : Tree :=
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
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (25000000 / 5300587) true))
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
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-48 / 37) false)))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-59 / 96) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-17 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-59 / 96) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-59 / 96) true)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-17 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-17 / 64) true)))
            (Tree.witness (-59 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRRRTree : Tree :=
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
          (Tree.witness (-17 / 64) true)
          (Tree.witness (-59 / 96) true))))
    (Tree.split
      (Tree.witness (-59 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-48 / 37) false))))
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (271 / 512), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (271 / 512), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (271 / 512), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-48 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-119 / 192) true))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-59 / 96) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))))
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
                      (Tree.witness (-59 / 96) true)
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true)))
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-59 / 96) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-59 / 96) true))))
          (Tree.witness (-119 / 192) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRLL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (155 / 256), (311 / 512), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (155 / 256), (311 / 512), (71 / 256), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (29 / 192) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))))
            (Tree.witness (-48 / 37) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (29 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (-17 / 64) true))
            (Tree.witness (29 / 192) false))
          (Tree.witness (-59 / 96) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (311 / 512), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (311 / 512), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 3 = (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (155 / 256), (311 / 512), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 3 = (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (311 / 512), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-17 / 64) true))
            (Tree.witness (-59 / 96) true)))))
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (271 / 512), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (271 / 512), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (271 / 512), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (271 / 512), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-189 / 512), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-189 / 512), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRR
private def cover5RLRRRLRRRLLLLLLTree : Tree :=
  (Tree.witness (-127 / 192) true)

private theorem cover5RLRRRLRRRLLLLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 0 cover5RLRRRLRRRLLLLLLTree (by decide +kernel)

private def cover5RLRRRLRRRLLLLLRLLLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (23 / 192) false))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (-73 / 192) true)))
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (19 / 192) false))
                (Tree.witness (-79 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.witness (7 / 64) false)))
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.witness (19 / 192) false))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (7 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-23 / 64) true))
              (Tree.witness (5 / 48) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5RLRRRLRRRLLLLLRLLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5RLRRRLRRRLLLLLRLLLTree (by decide +kernel)

private def cover5RLRRRLRRRLLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-89 / 192) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-27 / 64) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (23 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (-3 / 8) true))
              (Tree.witness (23 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 48) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (7 / 64) false))))))
        (Tree.split
          (Tree.witness (-64 / 23) true)
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5RLRRRLRRRLLLLLRLLR : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5RLRRRLRRRLLLLLRLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRLLLLLRLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRRRLLLLLRLLL) (hr.symm ▸ cover5RLRRRLRRRLLLLLRLLR)

private def cover5RLRRRLRRRLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (5 / 48) false))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (19 / 192) false))
                (Tree.witness (-7 / 16) true))
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (-23 / 64) true)))
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-37 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-37 / 96) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (64 / 15) true))
                  (Tree.witness (19 / 192) false))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (1 / 12) false)
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (3 / 32) false)))
              (Tree.witness (19 / 192) false)))
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-37 / 96) true))
                        (Tree.witness (19 / 192) false))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (3 / 32) false))))
        (Tree.witness (1 / 12) false))))

private theorem cover5RLRRRLRRRLLLLLRLRL : Exterior false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5RLRRRLRRRLLLLLRLRLTree (by decide +kernel)

private def cover5RLRRRLRRRLLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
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
                    (Tree.witness (-71 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (11 / 96) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5RLRRRLRRRLLLLLRLRR : Exterior false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 3 cover5RLRRRLRRRLLLLLRLRRTree (by decide +kernel)


private theorem cover5RLRRRLRRRLLLLLRLR : Exterior false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRRRLLLLLRLRL) (hr.symm ▸ cover5RLRRRLRRRLLLLLRLRR)


private theorem cover5RLRRRLRRRLLLLLRL : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRRRLLLLLRLL) (hr.symm ▸ cover5RLRRRLRRRLLLLLRLR)

private def cover5RLRRRLRRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 12) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (1 / 12) false)))
    (Tree.witness (7 / 96) false))

private theorem cover5RLRRRLRRRLLLLLRR : Exterior false true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 1 cover5RLRRRLRRRLLLLLRRTree (by decide +kernel)


private theorem cover5RLRRRLRRRLLLLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRRRLLLLLRL) (hr.symm ▸ cover5RLRRRLRRRLLLLLRR)


private theorem cover5RLRRRLRRRLLLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRRRLLLLLL) (hr.symm ▸ cover5RLRRRLRRRLLLLLR)

private def cover5RLRRRLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.witness (5 / 48) false))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5RLRRRLRRRLLLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) 4 cover5RLRRRLRRRLLLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRLLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLRRRLLLLL) (hr.symm ▸ cover5RLRRRLRRRLLLLR)

private def cover5RLRRRLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-64 / 23) true))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 17) true)
          (Tree.witness (-17 / 24) true))
        (Tree.witness (7 / 64) false))))

private theorem cover5RLRRRLRRRLLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5RLRRRLRRRLLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRRRLLLL) (hr.symm ▸ cover5RLRRRLRRRLLLR)

private def cover5RLRRRLRRRLLRTree : Tree :=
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
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (48 / 11) true)))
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
                              (Tree.witness (48 / 11) true)
                              (Tree.witness (-65 / 96) true)))
                          (Tree.witness (3 / 32) false))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-45 / 64) true))
                    (Tree.witness (-67 / 96) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (-35 / 48) true))
            (Tree.witness (-145 / 192) true))
          (Tree.witness (-3 / 4) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5RLRRRLRRRLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover5RLRRRLRRRLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRRRLLL) (hr.symm ▸ cover5RLRRRLRRRLLR)

private def cover5RLRRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 12) false)
      (Tree.witness (-67 / 96) true))
    (Tree.witness (-47 / 64) true))

private theorem cover5RLRRRLRRRLR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover5RLRRRLRRRLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRL : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRRRLL) (hr.symm ▸ cover5RLRRRLRRRLR)

public theorem cover5RLRRRLRRRL_checked : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := cover5RLRRRLRRRL
private def cover7LRRLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 83) false)
          (Tree.split
            (Tree.witness (192 / 155) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 83) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 155) false)
                      (Tree.witness (7 / 64) false))
                    (Tree.witness (32 / 27) false))
                  (Tree.witness (96 / 85) false)))
              (Tree.witness (192 / 157) false))))
        (Tree.split
          (Tree.witness (59 / 64) false)
          (Tree.split
            (Tree.witness (8 / 7) false)
            (Tree.witness (17 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (191 / 192) false)
          (Tree.split
            (Tree.witness (192 / 163) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (6 / 5) false)
                      (Tree.split
                        (Tree.witness (5 / 48) false)
                        (Tree.witness (192 / 161) false)))
                    (Tree.split
                      (Tree.witness (192 / 157) false)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-3 / 2) false)
                            (Tree.witness (17 / 192) false))
                          (Tree.witness (-96 / 65) false))
                        (Tree.witness (96 / 79) false))))
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.split
                      (Tree.witness (192 / 163) false)
                      (Tree.witness (17 / 192) false))))
                (Tree.split
                  (Tree.witness (-96 / 65) false)
                  (Tree.split
                    (Tree.witness (95 / 96) false)
                    (Tree.split
                      (Tree.witness (8 / 7) false)
                      (Tree.split
                        (Tree.witness (17 / 192) false)
                        (Tree.witness (8 / 7) false))))))
              (Tree.witness (48 / 41) false))))
        (Tree.split
          (Tree.witness (163 / 192) false)
          (Tree.split
            (Tree.witness (89 / 96) false)
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.witness (43 / 48) false))))))
    (Tree.witness (8 / 7) false))

private theorem cover7LRRLRRLRRLL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover7LRRLRRLRRLLTree (by decide +kernel)

private def cover7LRRLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-157 / 192) true)
                    (Tree.witness (64 / 53) false))
                  (Tree.witness (5 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 6) true)
                    (Tree.split
                      (Tree.witness (96 / 77) false)
                      (Tree.witness (-41 / 48) true)))
                  (Tree.witness (17 / 192) false))))
            (Tree.witness (1 / 12) false)))
        (Tree.witness (5 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 24) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (3 / 32) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-51 / 64) true)
                            (Tree.witness (5 / 64) false))
                          (Tree.witness (-155 / 192) true)))
                      (Tree.witness (1 / 12) false)))
                  (Tree.witness (13 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-157 / 192) true)
                    (Tree.split
                      (Tree.witness (-3 / 2) false)
                      (Tree.witness (-53 / 64) true)))
                  (Tree.witness (5 / 64) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 6) true)
                  (Tree.split
                    (Tree.witness (-5 / 6) true)
                    (Tree.split
                      (Tree.witness (64 / 55) false)
                      (Tree.witness (-41 / 48) true))))
                (Tree.witness (-5 / 6) true)))
            (Tree.witness (-13 / 16) true)))
        (Tree.witness (17 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-79 / 96) true)
          (Tree.split
            (Tree.witness (192 / 161) false)
            (Tree.witness (-57 / 64) true)))
        (Tree.split
          (Tree.witness (175 / 192) false)
          (Tree.split
            (Tree.witness (47 / 48) false)
            (Tree.witness (7 / 96) false))))
      (Tree.split
        (Tree.witness (-161 / 192) true)
        (Tree.split
          (Tree.witness (5 / 6) false)
          (Tree.split
            (Tree.witness (169 / 192) false)
            (Tree.witness (-7 / 8) true))))))

private theorem cover7LRRLRRLRRLR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover7LRRLRRLRRLRTree (by decide +kernel)


private theorem cover7LRRLRRLRRL : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover7LRRLRRLRRLL) (hr.symm ▸ cover7LRRLRRLRRLR)

private def cover7LRRLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 27) false)
        (Tree.witness (-49 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 155) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 143) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (32 / 25) false)
                          (Tree.witness (-192 / 127) false))
                        (Tree.witness (64 / 49) false)))
                    (Tree.witness (32 / 23) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 13) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (96 / 79) false)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-48 / 31) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 83) false)
                      (Tree.split
                        (Tree.witness (-192 / 125) false)
                        (Tree.witness (96 / 83) false)))
                    (Tree.split
                      (Tree.witness (64 / 51) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 155) false))))))
              (Tree.witness (96 / 79) false)))
          (Tree.witness (192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 43) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (63 / 64) false)))
          (Tree.split
            (Tree.witness (192 / 163) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (1) false))))))
    (Tree.witness (64 / 55) false))

private theorem cover7LRRLRRLRRRL : Exterior false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 cover7LRRLRRLRRRLTree (by decide +kernel)

private def cover7LRRLRRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 71) false)
                  (Tree.witness (5 / 64) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 12) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (64 / 49) false))
                  (Tree.witness (17 / 192) false))
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (64 / 47) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (64 / 53) false)
            (Tree.split
              (Tree.witness (96 / 77) false)
              (Tree.witness (96 / 85) false))))
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.witness (192 / 53) true))
              (Tree.witness (1 / 16) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.split
                  (Tree.witness (64 / 49) false)
                  (Tree.witness (-169 / 192) true)))
              (Tree.witness (1 / 16) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (96 / 67) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (192 / 139) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 139) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.witness (1 / 16) false))
                (Tree.witness (32 / 23) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (96 / 73) false)
            (Tree.split
              (Tree.witness (32 / 9) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 73) false)
                  (Tree.witness (5 / 96) false))
                (Tree.witness (192 / 143) false)))))))
    (Tree.split
      (Tree.witness (13 / 192) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover7LRRLRRLRRRRLL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 3 cover7LRRLRRLRRRRLLTree (by decide +kernel)

private def cover7LRRLRRLRRRRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.witness (96 / 73) false))
              (Tree.witness (-49 / 192) true))
            (Tree.witness (-48 / 31) false))
          (Tree.split
            (Tree.witness (16 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 125) false)
                  (Tree.witness (-79 / 96) true))
                (Tree.witness (4 / 3) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 51) false)
                  (Tree.witness (-155 / 192) true))
                (Tree.witness (24 / 19) false)))))
        (Tree.split
          (Tree.witness (1 / 12) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 64) true)
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.witness (-5 / 6) true)))
              (Tree.witness (13 / 192) false))
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.witness (7 / 96) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.witness (-64 / 41) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (96 / 71) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (-9 / 32) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 41) false)
                  (Tree.witness (7 / 96) false))
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (64 / 47) false))))
              (Tree.witness (-13 / 48) true)))
          (Tree.split
            (Tree.witness (32 / 25) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.witness (-79 / 96) true))
                (Tree.witness (32 / 23) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 37) false)
                  (Tree.witness (13 / 192) false))
                (Tree.witness (192 / 145) false)))))))
    (Tree.split
      (Tree.witness (5 / 64) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (1 / 16) false))))

private theorem cover7LRRLRRLRRRRLRLLLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (7 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (7 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover7LRRLRRLRRRRLRLLLLLTree (by decide +kernel)

private def cover7LRRLRRLRRRRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 125) false)
        (Tree.split
          (Tree.witness (-32 / 21) false)
          (Tree.witness (-5 / 6) true)))
      (Tree.split
        (Tree.witness (-96 / 61) false)
        (Tree.split
          (Tree.witness (-64 / 41) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 16) true)
                (Tree.witness (4 / 3) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 61) false)
                  (Tree.witness (-5 / 6) true))
                (Tree.split
                  (Tree.witness (192 / 145) false)
                  (Tree.split
                    (Tree.witness (1 / 12) false)
                    (Tree.witness (-5 / 6) true)))))
            (Tree.witness (-64 / 41) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.split
                  (Tree.witness (-64 / 41) false)
                  (Tree.witness (13 / 192) false)))
              (Tree.witness (1 / 16) false))
            (Tree.witness (-64 / 41) false)))
        (Tree.witness (1 / 16) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (6 / 5) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 121) false)))
        (Tree.split
          (Tree.witness (1 / 16) false)
          (Tree.split
            (Tree.witness (7 / 96) false)
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.witness (5 / 96) false)))))))

private theorem cover7LRRLRRLRRRRLRLLLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover7LRRLRRLRRRRLRLLLLRTree (by decide +kernel)


private theorem cover7LRRLRRLRRRRLRLLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (7 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LRRLRRLRRRRLRLLLLL) (hr.symm ▸ cover7LRRLRRLRRRRLRLLLLR)

private def cover7LRRLRRLRRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 151) false)
          (Tree.witness (-27 / 32) true))
        (Tree.witness (64 / 49) false))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 161) false)
          (Tree.split
            (Tree.witness (13 / 192) false)
            (Tree.witness (-167 / 192) true)))
        (Tree.split
          (Tree.witness (192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 79) false)
              (Tree.split
                (Tree.witness (16 / 13) false)
                (Tree.witness (11 / 192) false)))
            (Tree.witness (96 / 77) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 16) true)
        (Tree.split
          (Tree.witness (96 / 73) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 64) true)
                (Tree.split
                  (Tree.witness (-163 / 192) true)
                  (Tree.witness (192 / 145) false)))
              (Tree.witness (-27 / 32) true))
            (Tree.witness (-55 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (8 / 7) false)
          (Tree.witness (-41 / 48) true))
        (Tree.split
          (Tree.witness (64 / 53) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-27 / 32) true)
                  (Tree.witness (24 / 19) false))
                (Tree.witness (1 / 16) false))
              (Tree.split
                (Tree.witness (-53 / 64) true)
                (Tree.split
                  (Tree.witness (-27 / 32) true)
                  (Tree.split
                    (Tree.witness (64 / 53) false)
                    (Tree.witness (-41 / 48) true)))))
            (Tree.witness (48 / 41) false))))))

private theorem cover7LRRLRRLRRRRLRLLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (1 / 8), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (1 / 8), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 cover7LRRLRRLRRRRLRLLLRTree (by decide +kernel)


private theorem cover7LRRLRRLRRRRLRLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (1 / 8), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LRRLRRLRRRRLRLLLL) (hr.symm ▸ cover7LRRLRRLRRRRLRLLLR)

private def cover7LRRLRRLRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-161 / 192) true)
                    (Tree.witness (192 / 143) false))
                  (Tree.witness (11 / 192) false))
                (Tree.split
                  (Tree.witness (-79 / 96) true)
                  (Tree.witness (1 / 16) false))))
            (Tree.witness (11 / 192) false)))
        (Tree.witness (3 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-161 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-79 / 96) true)
                    (Tree.split
                      (Tree.witness (-96 / 61) false)
                      (Tree.witness (-79 / 96) true)))
                  (Tree.witness (5 / 96) false))
                (Tree.witness (-64 / 41) false))
              (Tree.witness (-161 / 192) true))
            (Tree.witness (-163 / 192) true)))
        (Tree.witness (5 / 96) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 48) true)
        (Tree.split
          (Tree.witness (-169 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 192) false)
              (Tree.witness (-57 / 64) true))
            (Tree.witness (-43 / 48) true))))
      (Tree.witness (-167 / 192) true)))

private theorem cover7LRRLRRLRRRRLRLLR : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover7LRRLRRLRRRRLRLLRTree (by decide +kernel)


private theorem cover7LRRLRRLRRRRLRLL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LRRLRRLRRRRLRLLL) (hr.symm ▸ cover7LRRLRRLRRRRLRLLR)

private def cover7LRRLRRLRRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (4 / 3) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (4 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-8 / 5) false)
                  (Tree.witness (-59 / 192) true))
                (Tree.witness (-64 / 41) false))
              (Tree.split
                (Tree.witness (192 / 143) false)
                (Tree.witness (-8 / 5) false))))
          (Tree.witness (64 / 47) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 51) false))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-96 / 59) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (-5 / 16) true))))
    (Tree.witness (6 / 5) false))

private theorem cover7LRRLRRLRRRRLRLRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 1 cover7LRRLRRLRRRRLRLRLTree (by decide +kernel)

private def cover7LRRLRRLRRRRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.witness (1 / 16) false))
                (Tree.witness (48 / 35) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (96 / 71) false)
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (64 / 47) false)))))
        (Tree.split
          (Tree.witness (11 / 192) false)
          (Tree.split
            (Tree.witness (7 / 96) false)
            (Tree.split
              (Tree.witness (-53 / 64) true)
              (Tree.witness (3 / 64) false)))))
      (Tree.split
        (Tree.witness (48 / 35) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (-65 / 192) true))
              (Tree.witness (-65 / 192) true)))
          (Tree.witness (4 / 3) false))))
    (Tree.split
      (Tree.witness (5 / 96) false)
      (Tree.witness (-31 / 96) true)))

private theorem cover7LRRLRRLRRRRLRLRRLL : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (7 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (7 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 3 cover7LRRLRRLRRRRLRLRRLLTree (by decide +kernel)

private def cover7LRRLRRLRRRRLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 61) false)
                (Tree.split
                  (Tree.witness (96 / 71) false)
                  (Tree.witness (-64 / 41) false)))
              (Tree.witness (7 / 96) false))
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (192 / 143) false))))
          (Tree.split
            (Tree.witness (1 / 16) false)
            (Tree.witness (-61 / 192) true)))
        (Tree.witness (-192 / 119) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.witness (-27 / 32) true))
            (Tree.witness (192 / 139) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (-5 / 6) true))
              (Tree.witness (-27 / 32) true))
            (Tree.witness (48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-161 / 192) true)
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.witness (-161 / 192) true)))
          (Tree.split
            (Tree.witness (-53 / 64) true)
            (Tree.split
              (Tree.witness (48 / 37) false)
              (Tree.witness (-53 / 64) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 16) false)
        (Tree.split
          (Tree.witness (-77 / 96) true)
          (Tree.witness (3 / 64) false)))
      (Tree.witness (-163 / 192) true)))

private theorem cover7LRRLRRLRRRRLRLRRLRLL : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 cover7LRRLRRLRRRRLRLRRLRLLTree (by decide +kernel)

private def cover7LRRLRRLRRRRLRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 139) false)
          (Tree.witness (-65 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.witness (64 / 47) false)))
            (Tree.witness (192 / 139) false))
          (Tree.witness (-21 / 64) true)))
      (Tree.witness (192 / 145) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.witness (64 / 47) false))
              (Tree.witness (11 / 192) false))
            (Tree.witness (4 / 3) false))
          (Tree.witness (-21 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-8 / 5) false))
                (Tree.split
                  (Tree.witness (96 / 73) false)
                  (Tree.witness (-79 / 96) true)))
              (Tree.split
                (Tree.witness (11 / 192) false)
                (Tree.witness (-27 / 32) true)))
            (Tree.split
              (Tree.witness (96 / 73) false)
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.witness (96 / 71) false)
                  (Tree.witness (-79 / 96) true)))))
          (Tree.split
            (Tree.witness (5 / 96) false)
            (Tree.witness (-65 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 143) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 145) false)
              (Tree.witness (-41 / 48) true))
            (Tree.witness (192 / 143) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-161 / 192) true)
            (Tree.witness (96 / 71) false))
          (Tree.split
            (Tree.witness (-5 / 6) true)
            (Tree.split
              (Tree.witness (4 / 3) false)
              (Tree.witness (-27 / 32) true)))))))

private theorem cover7LRRLRRLRRRRLRLRRLRLR : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (7 / 8), (1)⟩ : Box) 0 cover7LRRLRRLRRRRLRLRRLRLRTree (by decide +kernel)


private theorem cover7LRRLRRLRRRRLRLRRLRL : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (3 / 4), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRRLRRLRRRRLRLRRLRLL) (hr.symm ▸ cover7LRRLRRLRRRRLRLRRLRLR)

private def cover7LRRLRRLRRRRLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.witness (11 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (64 / 51) false))
                (Tree.witness (3 / 64) false)))
            (Tree.witness (-29 / 96) true))))
      (Tree.witness (7 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (11 / 192) false))
              (Tree.witness (-21 / 64) true))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (5 / 96) false)))

private theorem cover7LRRLRRLRRRRLRLRRLRR : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 8), (-1 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 8), (-1 / 4), (3 / 4), (1)⟩ : Box) 4 cover7LRRLRRLRRRRLRLRRLRRTree (by decide +kernel)


private theorem cover7LRRLRRLRRRRLRLRRLR : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-3 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-3 / 8), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover7LRRLRRLRRRRLRLRRLRL) (hr.symm ▸ cover7LRRLRRLRRRRLRLRRLRR)


private theorem cover7LRRLRRLRRRRLRLRRL : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (7 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (0), (1 / 8), (7 / 8), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover7LRRLRRLRRRRLRLRRLL) (hr.symm ▸ cover7LRRLRRLRRRRLRLRRLR)

private def cover7LRRLRRLRRRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 71) false)
          (Tree.witness (-55 / 64) true))
        (Tree.witness (24 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 192) false)
              (Tree.split
                (Tree.witness (192 / 151) false)
                (Tree.witness (-55 / 192) true)))
            (Tree.witness (24 / 19) false))
          (Tree.witness (1 / 16) false))
        (Tree.split
          (Tree.witness (4 / 3) false)
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.witness (192 / 149) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.witness (-163 / 192) true))
            (Tree.witness (-167 / 192) true))
          (Tree.witness (-7 / 8) true))
        (Tree.split
          (Tree.witness (48 / 35) false)
          (Tree.split
            (Tree.split
              (Tree.witness (4 / 3) false)
              (Tree.witness (-55 / 64) true))
            (Tree.witness (-169 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 64) true)
                  (Tree.witness (48 / 37) false))
                (Tree.witness (3 / 64) false))
              (Tree.split
                (Tree.witness (-27 / 32) true)
                (Tree.witness (5 / 96) false)))
            (Tree.witness (-7 / 8) true))
          (Tree.witness (-57 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.split
                (Tree.witness (96 / 73) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 37) false)
                    (Tree.witness (3 / 64) false))
                  (Tree.witness (-59 / 192) true))))
            (Tree.witness (48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 8) true)
                  (Tree.witness (192 / 145) false))
                (Tree.witness (7 / 192) false))
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.witness (7 / 192) false)))
            (Tree.witness (-43 / 48) true))))))

private theorem cover7LRRLRRLRRRRLRLRRR : Exterior false false false (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 2 cover7LRRLRRLRRRRLRLRRRTree (by decide +kernel)


private theorem cover7LRRLRRLRRRRLRLRR : Exterior false false false (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (0), (1 / 8), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (1 / 8), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover7LRRLRRLRRRRLRLRRL) (hr.symm ▸ cover7LRRLRRLRRRRLRLRRR)


private theorem cover7LRRLRRLRRRRLRLR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 8), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover7LRRLRRLRRRRLRLRL) (hr.symm ▸ cover7LRRLRRLRRRRLRLRR)


private theorem cover7LRRLRRLRRRRLRL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRRLRRLRRRRLRLL) (hr.symm ▸ cover7LRRLRRLRRRRLRLR)

private def cover7LRRLRRLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 16) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (5 / 96) false)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (47 / 48) false)
                (Tree.witness (5 / 96) false))
              (Tree.split
                (Tree.witness (96 / 85) false)
                (Tree.witness (1 / 16) false)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (1 / 24) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (6 / 5) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (64 / 55) false)))
              (Tree.witness (-7 / 24) true))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (5 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.witness (16 / 13) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (1 / 32) false)))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover7LRRLRRLRRRRLRR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (1)⟩ : Box) 4 cover7LRRLRRLRRRRLRRTree (by decide +kernel)


private theorem cover7LRRLRRLRRRRLR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (-1 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 4), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover7LRRLRRLRRRRLRL) (hr.symm ▸ cover7LRRLRRLRRRRLRR)


private theorem cover7LRRLRRLRRRRL : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (0), (1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover7LRRLRRLRRRRLL) (hr.symm ▸ cover7LRRLRRLRRRRLR)

private def cover7LRRLRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 51) false)
          (Tree.witness (-57 / 64) true))
        (Tree.witness (32 / 9) true))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 85) false)
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.witness (-181 / 192) true)))
        (Tree.split
          (Tree.witness (6 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 161) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 77) false)
                    (Tree.witness (-181 / 192) true))
                  (Tree.witness (24 / 19) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-23 / 24) true)
              (Tree.witness (48 / 43) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 41) false)
          (Tree.witness (-43 / 48) true))
        (Tree.split
          (Tree.witness (48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 17) true)
                (Tree.split
                  (Tree.witness (-43 / 48) true)
                  (Tree.witness (24 / 7) true)))
              (Tree.split
                (Tree.witness (-83 / 96) true)
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.witness (192 / 155) false))))
            (Tree.witness (-173 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (63 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 192) false)
              (Tree.split
                (Tree.witness (-59 / 64) true)
                (Tree.witness (1 / 32) false)))
            (Tree.witness (-181 / 192) true)))
        (Tree.split
          (Tree.witness (1) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 27) false)
                    (Tree.witness (-181 / 192) true))
                  (Tree.witness (64 / 55) false))
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.split
                    (Tree.witness (96 / 79) false)
                    (Tree.witness (-15 / 16) true)))
                (Tree.witness (1 / 24) false)))
            (Tree.witness (96 / 89) false))))))

private theorem cover7LRRLRRLRRRRR : Exterior false false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 2 cover7LRRLRRLRRRRRTree (by decide +kernel)


private theorem cover7LRRLRRLRRRR : Exterior false false false (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover7LRRLRRLRRRRL) (hr.symm ▸ cover7LRRLRRLRRRRR)


private theorem cover7LRRLRRLRRR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover7LRRLRRLRRRL) (hr.symm ▸ cover7LRRLRRLRRRR)


private theorem cover7LRRLRRLRR : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LRRLRRLRRL) (hr.symm ▸ cover7LRRLRRLRRR)

public theorem cover7LRRLRRLRR_checked : Exterior false false false (⟨(-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := cover7LRRLRRLRR

end CFM.Six.PhaseCover
