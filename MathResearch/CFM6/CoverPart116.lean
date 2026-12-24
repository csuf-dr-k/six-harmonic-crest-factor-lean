module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4RRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 39) false)
          (Tree.witness (96 / 59) false))
        (Tree.witness (64 / 45) false))
      (Tree.witness (48 / 31) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.witness (64 / 15) true))
              (Tree.split
                (Tree.witness (-107 / 192) true)
                (Tree.witness (192 / 49) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (48 / 29) false))
              (Tree.witness (-115 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-103 / 192) true)
                      (Tree.witness (48 / 11) true))
                    (Tree.witness (-3 / 64) false))
                  (Tree.witness (-95 / 192) true))
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.witness (8 / 5) false)))
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (-97 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 9) true)
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 13) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (64 / 17) true)))
                  (Tree.witness (192 / 59) true))))
            (Tree.witness (96 / 25) true))
          (Tree.split
            (Tree.split
              (Tree.witness (8 / 5) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (192 / 125) false))))
            (Tree.witness (64 / 19) true)))
        (Tree.witness (192 / 131) false))))

private theorem cover4RRRRLLL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover4RRRRLLLTree (by decide +kernel)

private def cover4RRRRLLRLLLTree : Tree :=
  (Tree.witness (192 / 47) true)

private theorem cover4RRRRLLRLLL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover4RRRRLLRLLLTree (by decide +kernel)

private def cover4RRRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (3 / 2) false)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 23) true)
          (Tree.witness (-33 / 64) true))
        (Tree.witness (64 / 17) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (16 / 11) false)
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.split
                      (Tree.witness (16 / 11) false)
                      (Tree.witness (-50000000 / 38852541) true)))
                  (Tree.witness (192 / 49) true))
                (Tree.witness (32 / 23) false)))))
        (Tree.witness (96 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.witness (-89 / 192) true))
        (Tree.witness (4) true))))

private theorem cover4RRRRLLRLLRL : Exterior false true true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover4RRRRLLRLLRLTree (by decide +kernel)

private def cover4RRRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 65) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 21) false)
              (Tree.witness (96 / 25) true))
            (Tree.split
              (Tree.witness (32 / 21) false)
              (Tree.split
                (Tree.witness (192 / 125) false)
                (Tree.split
                  (Tree.witness (-15 / 32) true)
                  (Tree.witness (96 / 25) true)))))
          (Tree.witness (-47 / 96) true))
        (Tree.witness (3 / 2) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.witness (48 / 31) false)
              (Tree.split
                (Tree.witness (-192 / 167) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (96 / 23) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 45) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (3 / 2) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 137) false)
                    (Tree.witness (-15 / 32) true))
                  (Tree.witness (96 / 65) false))))
            (Tree.split
              (Tree.witness (24 / 17) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (192 / 131) false))))))
        (Tree.witness (192 / 127) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 53) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.witness (-31 / 64) true))
                  (Tree.witness (192 / 49) true)))
              (Tree.witness (32 / 9) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.witness (32 / 9) true))
                (Tree.witness (-97 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.witness (192 / 131) false))
                (Tree.witness (-49 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-15 / 32) true)
                      (Tree.witness (-50000000 / 38852541) true))
                    (Tree.witness (-1 / 2) true))
                  (Tree.witness (96 / 67) false))
                (Tree.witness (-15 / 32) true)))))
        (Tree.witness (96 / 29) true))))

private theorem cover4RRRRLLRLLRR : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover4RRRRLLRLLRRTree (by decide +kernel)


private theorem cover4RRRRLLRLLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4RRRRLLRLLRL) (hr.symm ▸ cover4RRRRLLRLLRR)


private theorem cover4RRRRLLRLL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RRRRLLRLLL) (hr.symm ▸ cover4RRRRLLRLLR)

private def cover4RRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 47) true)
    (Tree.witness (96 / 65) false))

private theorem cover4RRRRLLRLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover4RRRRLLRLRTree (by decide +kernel)


private theorem cover4RRRRLLRL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RRRRLLRLL) (hr.symm ▸ cover4RRRRLLRLR)

private def cover4RRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 49) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 47) true)
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.split
                    (Tree.witness (-1 / 24) false)
                    (Tree.witness (48 / 13) true))))
              (Tree.witness (192 / 47) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (-5 / 96) false))
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (-17 / 192) false)))
              (Tree.witness (64 / 17) true)))
          (Tree.split
            (Tree.witness (96 / 25) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 3) false)
                (Tree.split
                  (Tree.witness (64 / 17) true)
                  (Tree.split
                    (Tree.witness (-11 / 192) false)
                    (Tree.witness (-96 / 7) false))))
              (Tree.witness (-192 / 13) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.witness (192 / 55) true))
            (Tree.witness (-103 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.witness (48 / 13) true))
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.witness (24 / 7) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.witness (96 / 67) false))
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 64) true)
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (64 / 19) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 9) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-23 / 48) true)
                        (Tree.witness (64 / 17) true))
                      (Tree.witness (-95 / 192) true))
                    (Tree.split
                      (Tree.witness (96 / 29) true)
                      (Tree.split
                        (Tree.witness (-47 / 96) true)
                        (Tree.witness (192 / 53) true)))))
                (Tree.witness (-25 / 48) true))
              (Tree.witness (96 / 31) true))
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.split
                (Tree.witness (192 / 55) true)
                (Tree.witness (-107 / 192) true)))))))
    (Tree.witness (192 / 65) true))

private theorem cover4RRRRLLRR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover4RRRRLLRRTree (by decide +kernel)


private theorem cover4RRRRLLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRRRLLRL) (hr.symm ▸ cover4RRRRLLRR)


private theorem cover4RRRRLL : Exterior false true true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRRRLLL) (hr.symm ▸ cover4RRRRLLR)

private def cover4RRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 29) false)
        (Tree.witness (192 / 131) false))
      (Tree.witness (64 / 41) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 192) false)
                (Tree.witness (192 / 119) false))
              (Tree.witness (-5 / 96) false)))
          (Tree.witness (-7 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.witness (64 / 43) false))
              (Tree.witness (-109 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.witness (64 / 41) false))
              (Tree.witness (-55 / 96) true))
            (Tree.witness (-19 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 119) false)
              (Tree.split
                (Tree.witness (-1 / 32) false)
                (Tree.split
                  (Tree.witness (-1 / 64) false)
                  (Tree.witness (48 / 31) false))))
            (Tree.split
              (Tree.witness (48 / 31) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 5) false)
                  (Tree.witness (192 / 125) false))
                (Tree.witness (-48) false))))
          (Tree.witness (64 / 43) false))
        (Tree.witness (96 / 65) false))))

private theorem cover4RRRRLRL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover4RRRRLRLTree (by decide +kernel)

private def cover4RRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 19) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 23) false)
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (48 / 13) true))
              (Tree.split
                (Tree.witness (96 / 59) false)
                (Tree.split
                  (Tree.witness (64 / 39) false)
                  (Tree.split
                    (Tree.witness (-17 / 192) false)
                    (Tree.witness (-48 / 5) false))))))
          (Tree.witness (192 / 49) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 29) false)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (8 / 5) false)))
          (Tree.witness (48 / 11) true))
        (Tree.witness (-96 / 11) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 55) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 5) false)
            (Tree.witness (8 / 5) false))
          (Tree.witness (192 / 115) false)))
      (Tree.split
        (Tree.witness (48 / 29) false)
        (Tree.witness (-48 / 5) false))))

private theorem cover4RRRRLRRLLL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover4RRRRLRRLLLTree (by decide +kernel)

private def cover4RRRRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 43) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 21) false)
            (Tree.split
              (Tree.witness (48 / 31) false)
              (Tree.split
                (Tree.witness (-3 / 32) false)
                (Tree.witness (48 / 31) false))))
          (Tree.witness (64 / 43) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.split
              (Tree.witness (96 / 67) false)
              (Tree.witness (-33 / 64) true)))
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.witness (-23 / 192) false)))))
      (Tree.witness (192 / 127) false)))

private theorem cover4RRRRLRRLLRLL : Exterior false true true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover4RRRRLRRLLRLLTree (by decide +kernel)

private def cover4RRRRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 65) false)
        (Tree.witness (-50000000 / 38852541) true))
      (Tree.witness (32 / 21) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.split
                (Tree.witness (-7 / 96) false)
                (Tree.witness (192 / 55) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-8) false)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (64 / 17) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 7) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) true)
                          (Tree.witness (48 / 13) true))
                        (Tree.witness (-91 / 192) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) true)
                          (Tree.witness (48 / 13) true))
                        (Tree.witness (-11 / 24) true)))
                    (Tree.split
                      (Tree.witness (-19 / 192) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.witness (-5 / 48) false)))))
                (Tree.witness (192 / 53) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.split
                (Tree.witness (-19 / 192) false)
                (Tree.witness (32 / 21) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (48 / 31) false))
              (Tree.split
                (Tree.witness (-1 / 12) false)
                (Tree.witness (-32 / 3) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) true)
                (Tree.witness (96 / 65) false))
              (Tree.split
                (Tree.witness (-1 / 2) true)
                (Tree.witness (64 / 45) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (96 / 67) false))
              (Tree.split
                (Tree.witness (-91 / 192) true)
                (Tree.witness (48 / 35) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (64 / 43) false))
              (Tree.split
                (Tree.witness (-11 / 24) true)
                (Tree.witness (96 / 67) false)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (192 / 139) false))))))
      (Tree.witness (16 / 11) false)))

private theorem cover4RRRRLRRLLRLR : Exterior false true true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover4RRRRLRRLLRLRTree (by decide +kernel)


private theorem cover4RRRRLRRLLRL : Exterior false true true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRRRLRRLLRLL) (hr.symm ▸ cover4RRRRLRRLLRLR)

private def cover4RRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 125) false)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 21) false)
          (Tree.witness (192 / 137) false))
        (Tree.witness (192 / 125) false)))
    (Tree.split
      (Tree.witness (-6 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.witness (-17 / 192) false))
              (Tree.split
                (Tree.witness (-192 / 163) true)
                (Tree.split
                  (Tree.witness (-5 / 48) false)
                  (Tree.witness (-12) false))))
            (Tree.split
              (Tree.witness (3 / 2) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (192 / 125) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-1 / 8) false))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-48 / 37) true)))
        (Tree.witness (96 / 65) false))))

private theorem cover4RRRRLRRLLRR : Exterior false true true (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover4RRRRLRRLLRRTree (by decide +kernel)


private theorem cover4RRRRLRRLLR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(3 / 4), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover4RRRRLRRLLRL) (hr.symm ▸ cover4RRRRLRRLLRR)


private theorem cover4RRRRLRRLL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RRRRLRRLLL) (hr.symm ▸ cover4RRRRLRRLLR)

private def cover4RRRRLRRLRTree : Tree :=
  (Tree.witness (64 / 43) false)

private theorem cover4RRRRLRRLR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover4RRRRLRRLRTree (by decide +kernel)


private theorem cover4RRRRLRRL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RRRRLRRLL) (hr.symm ▸ cover4RRRRLRRLR)

private def cover4RRRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) false)
            (Tree.witness (-1 / 16) false))
          (Tree.witness (-192 / 13) false))
        (Tree.split
          (Tree.witness (-1 / 12) false)
          (Tree.witness (-64 / 3) false)))
      (Tree.split
        (Tree.witness (-32 / 3) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 11) false)
            (Tree.witness (-5 / 64) false))
          (Tree.witness (-32 / 3) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 96) false)
          (Tree.witness (-96 / 7) false))
        (Tree.split
          (Tree.witness (-7 / 64) false)
          (Tree.witness (-192 / 11) false)))
      (Tree.witness (-16) false)))

private theorem cover4RRRRLRRRLL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover4RRRRLRRRLLTree (by decide +kernel)

private def cover4RRRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 192) false)
          (Tree.witness (96 / 67) false))
        (Tree.split
          (Tree.witness (-97 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 2) true)
                    (Tree.witness (192 / 55) true))
                  (Tree.witness (-5 / 48) false)))
              (Tree.witness (-7 / 64) false))
            (Tree.witness (-37 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 64) false)
                    (Tree.split
                      (Tree.witness (-192 / 17) false)
                      (Tree.witness (-3 / 32) false)))
                  (Tree.witness (-7 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 32) false)
                    (Tree.witness (24 / 7) true))
                  (Tree.witness (-3 / 32) false)))
              (Tree.witness (-1 / 12) false))
            (Tree.split
              (Tree.witness (-95 / 192) true)
              (Tree.witness (-23 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 9) true)
              (Tree.witness (-16) false))
            (Tree.witness (64 / 47) false)))
        (Tree.split
          (Tree.witness (-11 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 61) true)
              (Tree.witness (-24) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 96) true)
                    (Tree.witness (96 / 31) true))
                  (Tree.witness (-109 / 192) true)))
              (Tree.witness (-11 / 96) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 8) false)
          (Tree.witness (192 / 131) false))
        (Tree.witness (-1 / 8) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 64) false)
          (Tree.split
            (Tree.witness (-16) false)
            (Tree.witness (32 / 23) false)))
        (Tree.split
          (Tree.witness (-9 / 64) false)
          (Tree.split
            (Tree.witness (-17 / 192) false)
            (Tree.witness (-9 / 64) false))))))

private theorem cover4RRRRLRRRLR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover4RRRRLRRRLRTree (by decide +kernel)


private theorem cover4RRRRLRRRL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover4RRRRLRRRLL) (hr.symm ▸ cover4RRRRLRRRLR)

private def cover4RRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 5) false)
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 67) false)
        (Tree.split
          (Tree.witness (64 / 21) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 5) false)
              (Tree.witness (192 / 139) false))
            (Tree.witness (64 / 21) true))))
      (Tree.split
        (Tree.witness (16 / 11) false)
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 11) false)
              (Tree.witness (192 / 137) false))
            (Tree.witness (-96) false))))))

private theorem cover4RRRRLRRRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover4RRRRLRRRRTree (by decide +kernel)


private theorem cover4RRRRLRRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover4RRRRLRRRL) (hr.symm ▸ cover4RRRRLRRRR)


private theorem cover4RRRRLRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRRRLRRL) (hr.symm ▸ cover4RRRRLRRR)


private theorem cover4RRRRLR : Exterior false true true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRRRLRL) (hr.symm ▸ cover4RRRRLRR)


private theorem cover4RRRRL : Exterior false true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover4RRRRLL) (hr.symm ▸ cover4RRRRLR)

private def cover4RRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-101 / 192) true)
      (Tree.split
        (Tree.witness (24 / 17) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-115 / 192) true))

private theorem cover4RRRRRLL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover4RRRRRLLTree (by decide +kernel)

private def cover4RRRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25 / 48) true)
        (Tree.witness (32 / 23) false))
      (Tree.witness (-53 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.witness (64 / 45) false))
                (Tree.witness (-97 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-33 / 64) true)
                  (Tree.witness (64 / 45) false))
                (Tree.witness (-103 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 48) true)
                  (Tree.witness (96 / 71) false))
                (Tree.witness (-33 / 64) true))))
          (Tree.witness (-13 / 24) true))
        (Tree.split
          (Tree.witness (96 / 67) false)
          (Tree.split
            (Tree.witness (64 / 47) false)
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.witness (1 / 3) false))
                (Tree.witness (-9 / 16) true))))))
      (Tree.split
        (Tree.witness (-103 / 192) true)
        (Tree.witness (64 / 49) false))))

private theorem cover4RRRRRLRLLLL : Exterior false true true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover4RRRRRLRLLLLTree (by decide +kernel)

private def cover4RRRRRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.witness (192 / 133) false))
                (Tree.witness (-13 / 24) true))))
          (Tree.witness (-55 / 96) true))
        (Tree.split
          (Tree.witness (96 / 65) false)
          (Tree.witness (-19 / 32) true)))
      (Tree.witness (-53 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 2) true)
                  (Tree.witness (192 / 139) false))
                (Tree.witness (-17 / 32) true))
              (Tree.split
                (Tree.witness (-192 / 143) true)
                (Tree.witness (-95 / 192) true)))
            (Tree.witness (-48 / 35) true))
          (Tree.witness (-96 / 23) false))
        (Tree.split
          (Tree.witness (24 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (32 / 23) false))
                (Tree.witness (-115 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-4) false)
                  (Tree.witness (96 / 71) false))
                (Tree.witness (-109 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.witness (192 / 139) false))
                (Tree.witness (-113 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 23) true)
                  (Tree.witness (4 / 3) false))
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.witness (64 / 47) false)))))))
      (Tree.split
        (Tree.witness (-17 / 32) true)
        (Tree.witness (96 / 77) false))))

private theorem cover4RRRRRLRLLLR : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover4RRRRRLRLLLRTree (by decide +kernel)


private theorem cover4RRRRRLRLLL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RRRRRLRLLLL) (hr.symm ▸ cover4RRRRRLRLLLR)

private def cover4RRRRRLRLLRTree : Tree :=
  (Tree.witness (-55 / 96) true)

private theorem cover4RRRRRLRLLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover4RRRRRLRLLRTree (by decide +kernel)


private theorem cover4RRRRRLRLL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4RRRRRLRLLL) (hr.symm ▸ cover4RRRRRLRLLR)

private def cover4RRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 47) false)
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 51) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 73) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (7 / 24) false))
          (Tree.witness (24 / 19) false)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 19) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (29 / 96) false)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (19 / 64) false))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover4RRRRRLRLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover4RRRRRLRLRTree (by decide +kernel)


private theorem cover4RRRRRLRL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4RRRRRLRLL) (hr.symm ▸ cover4RRRRRLRLR)

private def cover4RRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-109 / 192) true)
    (Tree.witness (8 / 7) false))

private theorem cover4RRRRRLRR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover4RRRRRLRRTree (by decide +kernel)


private theorem cover4RRRRRLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4RRRRRLRL) (hr.symm ▸ cover4RRRRRLRR)


private theorem cover4RRRRRL : Exterior false true true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4RRRRRLL) (hr.symm ▸ cover4RRRRRLR)

private def cover4RRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 48) true)
                (Tree.witness (64 / 45) false))
              (Tree.witness (-55 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 24) true)
                (Tree.witness (192 / 133) false))
              (Tree.witness (-37 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.witness (-107 / 192) true))
                (Tree.witness (16 / 11) false))
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (192 / 139) false)))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.witness (64 / 45) false)
        (Tree.witness (-2 / 3) true)))
    (Tree.split
      (Tree.witness (-113 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.witness (192 / 143) false)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover4RRRRRRL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover4RRRRRRLTree (by decide +kernel)

private def cover4RRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 47) true)
                    (Tree.witness (-35 / 64) true))
                  (Tree.witness (-96 / 71) true))
                (Tree.witness (-96 / 71) true))
              (Tree.witness (-13 / 24) true))
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-37 / 64) true)
                      (Tree.witness (64 / 45) false))
                    (Tree.witness (-29 / 48) true)))
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.split
                    (Tree.witness (-64 / 45) true)
                    (Tree.witness (-55 / 96) true))))))
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.witness (64 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) true)
            (Tree.split
              (Tree.witness (64 / 45) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 67) true)
                    (Tree.witness (192 / 149) false))
                  (Tree.witness (-64 / 45) true))
                (Tree.witness (-24 / 17) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 192) true)
                (Tree.witness (-48 / 35) true))
              (Tree.witness (-107 / 192) true))
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.witness (-64 / 43) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 35) true)
            (Tree.witness (48 / 35) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (-192 / 143) true)))
              (Tree.witness (-9 / 16) true))
            (Tree.witness (192 / 145) false)))
        (Tree.split
          (Tree.witness (-64 / 47) true)
          (Tree.split
            (Tree.witness (-192 / 139) true)
            (Tree.witness (96 / 77) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 32) true)
        (Tree.split
          (Tree.witness (-192 / 37) false)
          (Tree.witness (-115 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 65) true)
            (Tree.split
              (Tree.witness (-96 / 61) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-96 / 61) true))))

private theorem cover4RRRRRRRLL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover4RRRRRRRLLTree (by decide +kernel)

private def cover4RRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 71) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (48 / 37) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 125) true)
                      (Tree.witness (7 / 24) false))
                    (Tree.witness (192 / 149) false)))
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.witness (-48 / 31) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (4 / 3) false)
              (Tree.witness (-67 / 96) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (32 / 25) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (96 / 73) false))
          (Tree.witness (64 / 51) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 125) true)
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.witness (-48 / 31) true)))
            (Tree.witness (96 / 79) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (32 / 25) false))))))

private theorem cover4RRRRRRRLR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover4RRRRRRRLRTree (by decide +kernel)


private theorem cover4RRRRRRRL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4RRRRRRRLL) (hr.symm ▸ cover4RRRRRRRLR)

private def cover4RRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.split
                (Tree.witness (24 / 19) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-113 / 192) true)))
        (Tree.split
          (Tree.witness (-13 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.split
                (Tree.witness (192 / 149) false)
                (Tree.witness (-115 / 192) true)))
            (Tree.witness (-109 / 192) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.witness (64 / 51) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover4RRRRRRRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover4RRRRRRRRTree (by decide +kernel)


private theorem cover4RRRRRRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4RRRRRRRL) (hr.symm ▸ cover4RRRRRRRR)


private theorem cover4RRRRRR : Exterior false true true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4RRRRRRL) (hr.symm ▸ cover4RRRRRRR)


private theorem cover4RRRRR : Exterior false true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4RRRRRL) (hr.symm ▸ cover4RRRRRR)


private theorem cover4RRRR : Exterior false true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover4RRRRL) (hr.symm ▸ cover4RRRRR)

public theorem cover4RRRR_checked : Exterior false true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover4RRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 38852541) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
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
            (Tree.witness (-192 / 149) false)
            (Tree.split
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
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (192 / 41) true))
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-50000000 / 38852541) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (192 / 41) true))))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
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
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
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
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-192 / 71) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLLTree : Tree :=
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
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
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
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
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
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-13 / 48) true)))))
        (Tree.witness (29 / 192) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLRRTree : Tree :=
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
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-53 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-13 / 48) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLRTree : Tree :=
  (Tree.witness (7 / 48) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true)))))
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
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (-192 / 71) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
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
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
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
                      (Tree.witness (-55 / 192) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-29 / 96) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-7 / 24) true)))))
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
            (Tree.witness (-29 / 96) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-7 / 24) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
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
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (7 / 48) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-13 / 48) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-9 / 32) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-53 / 192) true)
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
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-55 / 192) true))
        (Tree.witness (9 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (9 / 64) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLR
private def cover5LLRRRRRRRRRRLRLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.witness (-21 / 64) true))
              (Tree.witness (19 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (-61 / 192) true))
              (Tree.witness (11 / 96) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.witness (5 / 48) false)))
              (Tree.witness (7 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 49) true)
                        (Tree.witness (-59 / 192) true))
                      (Tree.witness (-133 / 192) true))
                    (Tree.witness (-45 / 64) true))
                  (Tree.witness (-45 / 64) true)))
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.witness (-11 / 16) true))
                    (Tree.witness (-67 / 96) true))
                  (Tree.witness (-67 / 96) true))))))
        (Tree.witness (19 / 192) false))
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.witness (3 / 32) false)
                (Tree.witness (-11 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (-45 / 64) true))
                  (Tree.witness (-17 / 24) true))
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.witness (-11 / 32) true)))))))
    (Tree.split
      (Tree.witness (5 / 48) false)
      (Tree.split
        (Tree.witness (-5 / 16) true)
        (Tree.witness (19 / 192) false))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLRLL : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (-11 / 16) true))
                (Tree.witness (-133 / 192) true)))
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.witness (-65 / 96) true))))
          (Tree.witness (-67 / 96) true))
        (Tree.witness (-17 / 24) true))
      (Tree.witness (-17 / 24) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-11 / 16) true))
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-45 / 64) true)))
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-67 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.witness (-65 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (-71 / 192) true))
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (-23 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.witness (-1 / 3) true)))
          (Tree.witness (-45 / 64) true)))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLRLRL : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.witness (19 / 192) false)))
        (Tree.witness (-45 / 64) true))
      (Tree.witness (-45 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-45 / 64) true)))
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.witness (-137 / 192) true)))
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (-133 / 192) true)))
                (Tree.witness (19 / 192) false))
              (Tree.witness (-65 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-137 / 192) true))
                (Tree.witness (-23 / 32) true))
              (Tree.witness (-1 / 3) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.witness (-17 / 48) true))
            (Tree.witness (-5 / 16) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.witness (-21 / 64) true))
            (Tree.witness (3 / 32) false))
          (Tree.witness (-133 / 192) true)))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLRLRR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) 4 cover5LLRRRRRRRRRRLRLRLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLRLR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (15 / 16), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLRLRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLRL : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLRLR)

private def cover5LLRRRRRRRRRRLRLRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (4) true)
            (Tree.witness (-23 / 32) true))
          (Tree.witness (-139 / 192) true))
        (Tree.witness (-139 / 192) true))
      (Tree.split
        (Tree.witness (192 / 47) true)
        (Tree.split
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.witness (192 / 49) true))))
          (Tree.witness (96 / 23) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.witness (-23 / 32) true))
          (Tree.witness (-35 / 48) true))
        (Tree.witness (-35 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 25) true)
                  (Tree.witness (3 / 32) false))
                (Tree.witness (192 / 49) true))))
          (Tree.witness (192 / 47) true))
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (-45 / 64) true)))
              (Tree.witness (3 / 32) false)))
          (Tree.witness (192 / 49) true)))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLRRL : Exterior false true false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRRRRLRLRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-35 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.witness (192 / 49) true)))
            (Tree.witness (-45 / 64) true))
          (Tree.witness (-137 / 192) true))
        (Tree.witness (-137 / 192) true)))
    (Tree.split
      (Tree.witness (-47 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.witness (-137 / 192) true))))
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (4) true))
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.witness (-137 / 192) true)))))
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.split
                (Tree.witness (-35 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 96) true)
                      (Tree.witness (-137 / 192) true))
                    (Tree.witness (-23 / 32) true))
                  (Tree.witness (-23 / 32) true)))))
          (Tree.witness (-17 / 24) true))
        (Tree.witness (-137 / 192) true))))

private theorem cover5LLRRRRRRRRRRLRLRLRRLRRR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 3 cover5LLRRRRRRRRRRLRLRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRRRRLRLRLRRLRR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLRRR)


private theorem cover5LLRRRRRRRRRRLRLRLRRLR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRRRRLRLRLRRLRR)

public theorem cover5LLRRRRRRRRRRLRLRLRRLR_checked : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 2), (5 / 8)⟩ : Box) := cover5LLRRRRRRRRRRLRLRLRRLR
private def cover7LLRLRRRRLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 3) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 133) false)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 137) false)))
          (Tree.witness (-65 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 43) false)
            (Tree.split
              (Tree.witness (-3 / 2) false)
              (Tree.split
                (Tree.witness (16 / 11) false)
                (Tree.witness (-96 / 65) false))))
          (Tree.witness (16 / 11) false))
        (Tree.split
          (Tree.witness (-192 / 125) false)
          (Tree.split
            (Tree.witness (-48 / 31) false)
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.witness (24 / 17) false)))))))

private theorem cover7LLRLRRRRLRRRRRRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 cover7LLRLRRRRLRRRRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.split
                      (Tree.witness (-23 / 64) true)
                      (Tree.split
                        (Tree.witness (-1 / 3) true)
                        (Tree.witness (-73 / 96) true))))
                  (Tree.witness (-3 / 8) true))
                (Tree.witness (-1 / 3) true)))))
        (Tree.witness (-25 / 64) true))
      (Tree.witness (-67 / 192) true)))

private theorem cover7LLRLRRRRLRRRRRRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 cover7LLRLRRRRLRRRRRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-21 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.witness (96 / 67) false)))
          (Tree.witness (-17 / 48) true))
        (Tree.witness (-31 / 96) true)))
    (Tree.witness (24 / 17) false))

private theorem cover7LLRLRRRRLRRRRRRRRLLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRRRRRLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 192) false)
                  (Tree.witness (-1 / 3) true))
                (Tree.witness (5 / 64) false)))))
        (Tree.witness (-17 / 48) true))
      (Tree.witness (-21 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.split
                      (Tree.witness (-65 / 192) true)
                      (Tree.witness (96 / 67) false)))
                  (Tree.witness (-65 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 17) false)
                    (Tree.witness (-49 / 64) true))
                  (Tree.witness (192 / 133) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 3) true)
                      (Tree.witness (-3 / 4) true))
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (-1 / 3) true)))))
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 96) true)
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (-149 / 192) true))))
                (Tree.split
                  (Tree.witness (-145 / 192) true)
                  (Tree.witness (-21 / 64) true)))
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.split
                  (Tree.witness (-25 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (-149 / 192) true))
                    (Tree.witness (-149 / 192) true)))))))
        (Tree.witness (-11 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (5 / 64) false))
                  (Tree.witness (-65 / 192) true))
                (Tree.witness (-21 / 64) true))))
          (Tree.witness (7 / 96) false))
        (Tree.witness (-67 / 192) true))))

private theorem cover7LLRLRRRRLRRRRRRRRLLLRL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRRRRRRLLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 133) false)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 133) false)
          (Tree.split
            (Tree.witness (7 / 96) false)
            (Tree.witness (64 / 45) false)))
        (Tree.witness (16 / 11) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.split
                  (Tree.witness (-149 / 192) true)
                  (Tree.witness (16 / 11) false))))
            (Tree.witness (-73 / 96) true))
          (Tree.witness (-149 / 192) true))
        (Tree.witness (192 / 133) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.witness (-61 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-149 / 192) true)
                  (Tree.witness (96 / 67) false))
                (Tree.split
                  (Tree.witness (-37 / 48) true)
                  (Tree.split
                    (Tree.witness (96 / 67) false)
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (-19 / 24) true))))))
            (Tree.split
              (Tree.witness (96 / 67) false)
              (Tree.witness (-151 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.witness (-19 / 24) true))
            (Tree.witness (-77 / 96) true)))
        (Tree.split
          (Tree.witness (192 / 133) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 45) false)
              (Tree.split
                (Tree.witness (24 / 17) false)
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.witness (-65 / 192) true))))
            (Tree.witness (96 / 67) false))))))

private theorem cover7LLRLRRRRLRRRRRRRRLLLRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRRRRRRLLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRRRRLLLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 16), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRLLLRR)


private theorem cover7LLRLRRRRLRRRRRRRRLLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRLLLR)

private def cover7LLRLRRRRLRRRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 131) false)
    (Tree.split
      (Tree.witness (-3 / 8) true)
      (Tree.witness (16 / 11) false)))

private theorem cover7LLRLRRRRLRRRRRRRRLLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 0 cover7LLRLRRRRLRRRRRRRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRRRRLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRLLR)

private def cover7LLRLRRRRLRRRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.witness (-31 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 17) false)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (32 / 23) false)))
              (Tree.witness (96 / 67) false))
            (Tree.witness (-29 / 96) true))))
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 96) false)
              (Tree.witness (32 / 23) false))
            (Tree.witness (-59 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.split
                    (Tree.witness (1 / 12) false)
                    (Tree.split
                      (Tree.witness (-25 / 32) true)
                      (Tree.witness (13 / 192) false))))
                (Tree.witness (1 / 16) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (64 / 45) false))
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.split
                    (Tree.witness (7 / 96) false)
                    (Tree.split
                      (Tree.witness (32 / 23) false)
                      (Tree.witness (1 / 16) false))))))
            (Tree.witness (13 / 192) false)))))
    (Tree.witness (-21 / 64) true))

private theorem cover7LLRLRRRRLRRRRRRRRLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 4 cover7LLRLRRRRLRRRRRRRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRRRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRLR)

private def cover7LLRLRRRRLRRRRRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 43) false)
            (Tree.split
              (Tree.witness (-192 / 127) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 2) false)
                    (Tree.witness (192 / 131) false))
                  (Tree.split
                    (Tree.witness (-3 / 2) false)
                    (Tree.witness (-21 / 64) true)))
                (Tree.witness (-64 / 43) false))))
          (Tree.witness (-65 / 192) true))
        (Tree.split
          (Tree.witness (-32 / 21) false)
          (Tree.witness (-67 / 192) true)))
      (Tree.witness (-3 / 2) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (-192 / 127) false))
              (Tree.witness (-73 / 96) true)))
          (Tree.witness (192 / 131) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 21) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 21) false)
                    (Tree.witness (16 / 11) false))
                  (Tree.split
                    (Tree.witness (-192 / 127) false)
                    (Tree.witness (64 / 45) false)))
                (Tree.witness (-3 / 2) false))
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.witness (-25 / 32) true))))
          (Tree.witness (64 / 45) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 2) false)
          (Tree.witness (32 / 23) false))
        (Tree.witness (-192 / 125) false))))

private theorem cover7LLRLRRRRLRRRRRRRRRLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRRRRRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRRRRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.witness (-67 / 192) true))
            (Tree.witness (-192 / 127) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (-145 / 192) true)))
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (64 / 45) false))
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-149 / 192) true)))))
          (Tree.split
            (Tree.witness (-145 / 192) true)
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.split
                (Tree.witness (-3 / 2) false)
                (Tree.witness (-149 / 192) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.witness (-67 / 192) true)))
          (Tree.witness (-145 / 192) true))
        (Tree.witness (-149 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (-71 / 96) true))
              (Tree.witness (-23 / 64) true))
            (Tree.witness (-1 / 3) true))))
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (-37 / 48) true))
                (Tree.witness (-37 / 48) true))
              (Tree.witness (-23 / 64) true))
            (Tree.witness (-1 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.witness (-17 / 48) true)))))))

private theorem cover7LLRLRRRRLRRRRRRRRRLLRLLL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRRRRRRRLLRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRRRRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 21) false)
                (Tree.witness (-25 / 32) true))
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.witness (-65 / 192) true)))
          (Tree.witness (-192 / 125) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.witness (-11 / 32) true))
            (Tree.witness (-21 / 64) true)))
        (Tree.witness (-49 / 64) true)))
    (Tree.split
      (Tree.witness (-11 / 32) true)
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.witness (-17 / 48) true))
            (Tree.witness (-65 / 192) true))))))

private theorem cover7LLRLRRRRLRRRRRRRRRLLRLLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-11 / 16), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-11 / 16), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRRRRRRRLLRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRRRRRLLRLL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-3 / 4), (-11 / 16), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-11 / 16), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRRLLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRRLLRLLR)

private def cover7LLRLRRRRLRRRRRRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 43) false)
        (Tree.witness (-149 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-143 / 192) true)
                (Tree.witness (-17 / 48) true))
              (Tree.split
                (Tree.witness (-192 / 127) false)
                (Tree.witness (-17 / 48) true)))
            (Tree.witness (-3 / 2) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.witness (-11 / 32) true)))
          (Tree.witness (-73 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 43) false)
        (Tree.witness (-37 / 48) true))
      (Tree.split
        (Tree.witness (-192 / 125) false)
        (Tree.split
          (Tree.witness (-67 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.witness (-67 / 192) true)))
            (Tree.witness (-149 / 192) true))))))

private theorem cover7LLRLRRRRLRRRRRRRRRLLRLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (15 / 16), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (15 / 16), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRRRRRRRLLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRRRRRLLRL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (15 / 16), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (15 / 16), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRRLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRRLLRLR)

private def cover7LLRLRRRRLRRRRRRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 48) true)
        (Tree.split
          (Tree.witness (64 / 45) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 96) true)
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.witness (192 / 133) false)))
              (Tree.witness (-25 / 32) true))
            (Tree.witness (-19 / 24) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.split
                  (Tree.witness (-19 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 96) true)
                      (Tree.witness (-151 / 192) true))
                    (Tree.witness (-151 / 192) true))))
              (Tree.witness (-151 / 192) true))
            (Tree.witness (-51 / 64) true))
          (Tree.witness (-77 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 23) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 45) false)
                    (Tree.witness (-151 / 192) true))
                  (Tree.witness (96 / 67) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 3) true)
                      (Tree.witness (-25 / 32) true))
                    (Tree.witness (-25 / 32) true))
                  (Tree.witness (-21 / 64) true))))
            (Tree.witness (24 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.witness (24 / 17) false))
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.witness (-21 / 64) true)))
              (Tree.witness (-149 / 192) true))
            (Tree.witness (-51 / 64) true)))))
    (Tree.split
      (Tree.witness (-145 / 192) true)
      (Tree.split
        (Tree.witness (-51 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 32) true)
                  (Tree.split
                    (Tree.witness (-192 / 125) false)
                    (Tree.witness (-149 / 192) true)))
                (Tree.split
                  (Tree.witness (-25 / 32) true)
                  (Tree.split
                    (Tree.witness (-32 / 21) false)
                    (Tree.witness (-149 / 192) true))))
              (Tree.witness (-37 / 48) true))
            (Tree.witness (-19 / 24) true))
          (Tree.witness (-19 / 24) true)))))

private theorem cover7LLRLRRRRLRRRRRRRRRLLRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRRRRRRRLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRRRRRLLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 16), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRRLLRR)


private theorem cover7LLRLRRRRLRRRRRRRRRLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRRLLR)

private def cover7LLRLRRRRLRRRRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-35 / 96) true)
      (Tree.witness (96 / 67) false))
    (Tree.split
      (Tree.witness (-23 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 133) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.split
                    (Tree.witness (64 / 45) false)
                    (Tree.witness (-11 / 32) true)))
                (Tree.witness (96 / 67) false)))
            (Tree.witness (16 / 11) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 67) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.split
                      (Tree.witness (-149 / 192) true)
                      (Tree.witness (-17 / 48) true)))
                  (Tree.witness (-37 / 48) true))
                (Tree.witness (-151 / 192) true)))
            (Tree.witness (192 / 133) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 17) false)
                  (Tree.split
                    (Tree.witness (32 / 23) false)
                    (Tree.witness (-64 / 41) false)))
                (Tree.witness (24 / 17) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-149 / 192) true)
                      (Tree.witness (-17 / 48) true))
                    (Tree.split
                      (Tree.witness (-49 / 64) true)
                      (Tree.witness (-23 / 64) true)))
                  (Tree.split
                    (Tree.witness (-49 / 64) true)
                    (Tree.split
                      (Tree.witness (-19 / 24) true)
                      (Tree.witness (-67 / 192) true))))
                (Tree.witness (-151 / 192) true)))
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.witness (96 / 67) false))))))))

private theorem cover7LLRLRRRRLRRRRRRRRRLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) 0 cover7LLRLRRRRLRRRRRRRRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRRRRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRRLR)

private def cover7LLRLRRRRLRRRRRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31 / 96) true)
      (Tree.witness (-192 / 127) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 21) false)
            (Tree.split
              (Tree.witness (-48 / 31) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-151 / 192) true)
                    (Tree.witness (96 / 67) false))
                  (Tree.split
                    (Tree.witness (-37 / 48) true)
                    (Tree.witness (192 / 137) false)))
                (Tree.witness (-32 / 21) false))))
          (Tree.split
            (Tree.witness (64 / 45) false)
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.witness (192 / 137) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 125) false)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 96) false)
                    (Tree.witness (-59 / 192) true))
                  (Tree.witness (-5 / 16) true))
                (Tree.witness (-192 / 125) false))))
          (Tree.witness (-61 / 192) true)))
      (Tree.witness (-192 / 125) false)))

private theorem cover7LLRLRRRRLRRRRRRRRRRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRRRRRRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 16) true)
          (Tree.witness (1 / 16) false))
        (Tree.witness (-11 / 32) true))
      (Tree.witness (-21 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 125) false)
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.witness (-192 / 125) false)))))
      (Tree.split
        (Tree.witness (1 / 16) false)
        (Tree.witness (-11 / 32) true))))

private theorem cover7LLRLRRRRLRRRRRRRRRRLRL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRRRRRRRRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRRRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 3) true)
                      (Tree.witness (-25 / 32) true))
                    (Tree.witness (-151 / 192) true)))
                (Tree.witness (13 / 192) false))
              (Tree.witness (-37 / 48) true))
            (Tree.witness (-77 / 96) true))
          (Tree.witness (-77 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.witness (-149 / 192) true))
                  (Tree.witness (-65 / 192) true))
                (Tree.witness (-1 / 3) true)))
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-51 / 64) true)
                  (Tree.witness (64 / 45) false))
                (Tree.split
                  (Tree.witness (-19 / 24) true)
                  (Tree.witness (192 / 139) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 96) true)
                  (Tree.witness (-21 / 64) true))
                (Tree.witness (-61 / 192) true)))
            (Tree.witness (-19 / 24) true))))
      (Tree.split
        (Tree.witness (1 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 32) true)
                  (Tree.witness (-21 / 64) true))
                (Tree.witness (-31 / 96) true))))
          (Tree.witness (11 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-51 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 31) false)
            (Tree.witness (-151 / 192) true))
          (Tree.witness (-19 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 125) false)
          (Tree.witness (-79 / 96) true))
        (Tree.split
          (Tree.witness (-96 / 61) false)
          (Tree.witness (13 / 192) false)))))

private theorem cover7LLRLRRRRLRRRRRRRRRRLRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 16), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRRRRRRRRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRRRRRRLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 8), (-1 / 16), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 16), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRRRLRR)


private theorem cover7LLRLRRRRLRRRRRRRRRRL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRRRLR)

private def cover7LLRLRRRRLRRRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-71 / 192) true)
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 125) false)
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (24 / 17) false)))
            (Tree.witness (-67 / 192) true))
          (Tree.witness (-21 / 64) true))))
    (Tree.split
      (Tree.witness (-35 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.split
                  (Tree.witness (192 / 137) false)
                  (Tree.split
                    (Tree.witness (192 / 137) false)
                    (Tree.split
                      (Tree.witness (-25 / 32) true)
                      (Tree.witness (-11 / 32) true))))))
            (Tree.witness (-17 / 48) true))
          (Tree.witness (-1 / 3) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.witness (32 / 23) false)
                  (Tree.split
                    (Tree.witness (192 / 139) false)
                    (Tree.witness (-96 / 61) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-151 / 192) true)
                      (Tree.witness (-17 / 48) true))
                    (Tree.witness (-11 / 32) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 32) true)
                    (Tree.split
                      (Tree.witness (-155 / 192) true)
                      (Tree.split
                        (Tree.witness (-1 / 3) true)
                        (Tree.witness (-155 / 192) true))))
                  (Tree.witness (-77 / 96) true))))
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 137) false)
                    (Tree.witness (-65 / 192) true))))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (-96 / 61) false)))
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-77 / 96) true)
                      (Tree.witness (-11 / 32) true))
                    (Tree.witness (-65 / 192) true))
                  (Tree.split
                    (Tree.witness (-51 / 64) true)
                    (Tree.witness (-21 / 64) true)))))
            (Tree.witness (-17 / 48) true))))))

private theorem cover7LLRLRRRRLRRRRRRRRRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (7 / 8), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (7 / 8), (1)⟩ : Box) 0 cover7LLRLRRRRLRRRRRRRRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRRRRRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (7 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (7 / 8), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRRRR)


private theorem cover7LLRLRRRRLRRRRRRRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRRR)


private theorem cover7LLRLRRRRLRRRRRRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRRR)


private theorem cover7LLRLRRRRLRRRRRRR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRRR)


private theorem cover7LLRLRRRRLRRRRRR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRRRR)

public theorem cover7LLRLRRRRLRRRRRR_checked : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := cover7LLRLRRRRLRRRRRR

end CFM.Six.PhaseCover
