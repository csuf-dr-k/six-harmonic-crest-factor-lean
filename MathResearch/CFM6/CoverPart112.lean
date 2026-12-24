module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4RRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 35) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.witness (-192 / 71) false))
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-33 / 64) true)
                      (Tree.split
                        (Tree.witness (-103 / 192) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) false)
                            (Tree.witness (-107 / 192) true))
                          (Tree.witness (-48 / 17) false))))
                    (Tree.witness (-115 / 192) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 2) true)
                      (Tree.split
                        (Tree.witness (-25 / 48) true)
                        (Tree.witness (-48 / 17) false)))
                    (Tree.witness (-9 / 16) true))))))
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.witness (-96 / 31) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 35) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (-48 / 35) true))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (-3) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 71) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 2) true)
                      (Tree.split
                        (Tree.witness (-33 / 64) true)
                        (Tree.witness (-50000000 / 38852541) true)))
                    (Tree.witness (-53 / 96) true)))
                (Tree.witness (-15 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.witness (-192 / 61) false))
            (Tree.witness (-192 / 53) false)))))
    (Tree.split
      (Tree.witness (-3) false)
      (Tree.witness (-192 / 55) false)))

private theorem cover4RRLLRL : Exterior false true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover4RRLLRLTree (by decide +kernel)

private def cover4RRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) false)
      (Tree.witness (-50000000 / 38852541) true))
    (Tree.witness (-96 / 29) false))

private theorem cover4RRLLRRLLL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover4RRLLRRLLLTree (by decide +kernel)

private def cover4RRLLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 64) true)
            (Tree.split
              (Tree.witness (-47 / 96) true)
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (-103 / 192) true))
        (Tree.witness (-25 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-49 / 96) true))
        (Tree.witness (-1 / 2) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 71) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-97 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.split
                    (Tree.witness (77 / 192) false)
                    (Tree.witness (-115 / 192) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-55 / 96) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-103 / 192) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-7 / 12) true))))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (-13 / 24) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-101 / 192) true))
                (Tree.witness (-23 / 48) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-192 / 61) false)))))

private theorem cover4RRLLRRLLRLL : Exterior false true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover4RRLLRRLLRLLTree (by decide +kernel)

private def cover4RRLLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.witness (-192 / 65) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.witness (-192 / 143) true))
            (Tree.witness (-48 / 37) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-101 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-109 / 192) true))
                (Tree.witness (-53 / 96) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-49 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-35 / 64) true))
                (Tree.witness (-101 / 192) true)))
            (Tree.split
              (Tree.witness (-31 / 192) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-5 / 32) false)))))
        (Tree.witness (-109 / 192) true)))
    (Tree.split
      (Tree.witness (-4 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-49 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-9 / 16) true)))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-1 / 2) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-35 / 64) true))))
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.witness (-17 / 32) true))))

private theorem cover4RRLLRRLLRLRL : Exterior false true true (⟨(3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover4RRLLRRLLRLRLTree (by decide +kernel)

private def cover4RRLLRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 192) false)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.split
              (Tree.witness (-35 / 192) false)
              (Tree.witness (-96 / 73) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-7 / 12) true)))
            (Tree.witness (-192 / 145) true)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-101 / 192) true)
              (Tree.witness (-96 / 73) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-96 / 73) true)))))

private theorem cover4RRLLRRLLRLRR : Exterior false true true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover4RRLLRRLLRLRRTree (by decide +kernel)


private theorem cover4RRLLRRLLRLR : Exterior false true true (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4RRLLRRLLRLRL) (hr.symm ▸ cover4RRLLRRLLRLRR)


private theorem cover4RRLLRRLLRL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RRLLRRLLRLL) (hr.symm ▸ cover4RRLLRRLLRLR)

private def cover4RRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-107 / 192) true)
      (Tree.witness (-64 / 19) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.split
                (Tree.witness (-55 / 96) true)
                (Tree.witness (-16 / 5) false)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 61) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 24) true)
                  (Tree.witness (-64 / 47) true))
                (Tree.witness (-4 / 3) true)))
            (Tree.witness (-32 / 9) false))
          (Tree.witness (-115 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 31) false)
          (Tree.witness (-19 / 32) true))
        (Tree.split
          (Tree.witness (-64 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 5) false)
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.witness (-64 / 47) true)))
            (Tree.witness (-24 / 7) false))))))

private theorem cover4RRLLRRLLRR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover4RRLLRRLLRRTree (by decide +kernel)


private theorem cover4RRLLRRLLR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4RRLLRRLLRL) (hr.symm ▸ cover4RRLLRRLLRR)


private theorem cover4RRLLRRLL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4RRLLRRLLL) (hr.symm ▸ cover4RRLLRRLLR)

private def cover4RRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.witness (-96 / 29) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 23) true)
              (Tree.witness (-97 / 192) true))
            (Tree.witness (-31 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-16 / 5) false)))
            (Tree.witness (-48 / 35) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-64 / 47) true)
                (Tree.witness (-25 / 48) true)))
            (Tree.witness (-32 / 23) true))
          (Tree.witness (-64 / 49) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.witness (-53 / 96) true))
          (Tree.witness (-96 / 29) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 43) true)
              (Tree.witness (-37 / 64) true))
            (Tree.witness (-64 / 41) true))
          (Tree.witness (-32 / 9) false)))))

private theorem cover4RRLLRRLR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover4RRLLRRLRTree (by decide +kernel)


private theorem cover4RRLLRRL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4RRLLRRLL) (hr.symm ▸ cover4RRLLRRLR)

private def cover4RRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-192 / 65) false)))
              (Tree.witness (-48 / 37) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (-96 / 29) false)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) true)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.witness (-96 / 29) false))))

private theorem cover4RRLLRRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover4RRLLRRRTree (by decide +kernel)


private theorem cover4RRLLRR : Exterior false true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4RRLLRRL) (hr.symm ▸ cover4RRLLRRR)


private theorem cover4RRLLR : Exterior false true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4RRLLRL) (hr.symm ▸ cover4RRLLRR)

public theorem cover4RRLLR_checked : Exterior false true true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := cover4RRLLR
private def cover5LLRRRRRLRLLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 37) false)
            (Tree.witness (-17 / 96) true))
          (Tree.witness (-96 / 79) false))
        (Tree.split
          (Tree.witness (16 / 9) false)
          (Tree.witness (-16 / 13) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 96) true)
                    (Tree.witness (-6 / 5) false))
                  (Tree.split
                    (Tree.witness (192 / 31) true)
                    (Tree.witness (-64 / 53) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 192) true)
                    (Tree.witness (-32 / 13) true))
                  (Tree.split
                    (Tree.witness (37 / 192) false)
                    (Tree.split
                      (Tree.witness (6) true)
                      (Tree.witness (35 / 192) false)))))
              (Tree.witness (-19 / 96) true))
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.witness (-7 / 32) true)))
          (Tree.split
            (Tree.witness (-192 / 77) true)
            (Tree.split
              (Tree.witness (-6 / 5) false)
              (Tree.witness (-48 / 19) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 31) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-16 / 13) false))
                  (Tree.witness (6) true))
                (Tree.witness (17 / 96) false))
              (Tree.witness (64 / 11) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 53) false)
              (Tree.witness (96 / 17) true))
            (Tree.split
              (Tree.witness (-96 / 79) false)
              (Tree.split
                (Tree.witness (64 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 37) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (16 / 3) true))))))))
    (Tree.split
      (Tree.witness (64 / 35) false)
      (Tree.split
        (Tree.witness (-7 / 32) true)
        (Tree.witness (16 / 3) true))))

private theorem cover5LLRRRRRLRLLLRLLLLLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLLLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 64) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 109) false)
                (Tree.witness (35 / 192) false))
              (Tree.witness (-19 / 96) true))
            (Tree.witness (-37 / 192) true))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-41 / 192) true))
            (Tree.witness (-13 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-13 / 64) true))
            (Tree.witness (-37 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-24 / 19) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 24) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (192 / 113) false)
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-19 / 96) true))))))
    (Tree.witness (-13 / 64) true))

private theorem cover5LLRRRRRLRLLLRLLLLLR : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLLLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLLLLR)

private def cover5LLRRRRRLRLLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 109) false)
              (Tree.witness (-192 / 73) true))
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-13 / 64) true))
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRLRLLLRLLLLR : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLLLR)

private def cover5LLRRRRRLRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.witness (-96 / 77) false)
                  (Tree.witness (6) true))))
            (Tree.witness (32 / 5) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (192 / 107) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (96 / 55) false))))
            (Tree.witness (32 / 19) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (6) true))
                (Tree.witness (17 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 51) false)
                  (Tree.witness (48 / 29) false))
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.witness (32 / 19) false)
                    (Tree.witness (11 / 64) false)))))
            (Tree.split
              (Tree.witness (6) true)
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (17 / 96) false)
                      (Tree.witness (64 / 11) true))
                    (Tree.witness (1 / 6) false))
                  (Tree.witness (96 / 17) true))))))
        (Tree.witness (192 / 109) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 155) false)
        (Tree.split
          (Tree.witness (16 / 9) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (96 / 59) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (12 / 7) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (192 / 109) false)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.witness (-50000000 / 38852541) false)))))))

private theorem cover5LLRRRRRLRLLLRLLLR : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLLR)

public theorem cover5LLRRRRRLRLLLRLLL_checked : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLLLRLLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRLTree : Tree :=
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (15 / 64), (31 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-29 / 48) true)))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-8 / 3) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-8 / 3) true)
                      (Tree.witness (15679283 / 100000000) false))))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLLRTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRL_checked : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLLTree : Tree :=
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 149) false))))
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
                            (Tree.witness (-60607241 / 100000000) true)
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
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-50000000 / 38852541) false))))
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLL_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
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
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))))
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
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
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
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRLTree : Tree :=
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
          (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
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
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-39 / 64) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))))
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
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.split
          (Tree.witness (-39 / 64) true)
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
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (-60607241 / 100000000) true))
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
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
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))))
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
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLRRTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-39 / 64) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (595 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (595 / 1024), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (527 / 1024), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (527 / 1024), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLRTree : Tree :=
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
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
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
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (263 / 512), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLR_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLLRLLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-17 / 64) true)))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (32 / 7) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (9 / 64) false)))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLL_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLL
private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-64 / 49) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-64 / 49) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-192 / 145) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLLTree : Tree :=
  (Tree.witness (-192 / 145) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-96 / 73) false)))
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-96 / 73) false)))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (9 / 64) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (9 / 64) false))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7 / 48) false)
                            (Tree.witness (-53 / 192) true))
                          (Tree.split
                            (Tree.witness (9 / 64) false)
                            (Tree.witness (-1638027 / 6250000) true))))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-96 / 73) false)))
                    (Tree.witness (9 / 64) false))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-53 / 192) true))
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 49) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-192 / 145) false))))))
    (Tree.witness (-64 / 49) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 73) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-41 / 64) true)))
          (Tree.witness (9 / 64) false))
        (Tree.witness (-31 / 48) true))
      (Tree.witness (-31 / 48) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-4 / 3) false)))))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-13 / 48) true)))
      (Tree.witness (-96 / 73) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (48 / 11) true)))
      (Tree.witness (-96 / 73) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.witness (-13 / 48) true))
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-96 / 73) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-192 / 145) false))
                (Tree.witness (192 / 43) true)))))
        (Tree.witness (-192 / 145) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (7 / 48) false)))
          (Tree.witness (9 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-41 / 64) true))))
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (9 / 64) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.witness (-13 / 48) true))))
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-41 / 64) true))))
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-61 / 96) true)))
              (Tree.witness (9 / 64) false))))
        (Tree.witness (-61 / 96) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (21 / 64), (43 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (21 / 64), (43 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-192 / 145) false))))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true)))
            (Tree.witness (-53 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-192 / 145) false)))
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.witness (-53 / 192) true)))
                  (Tree.witness (-41 / 64) true))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (43 / 128), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (43 / 128), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (21 / 64), (11 / 32)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (21 / 64), (43 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (21 / 64), (11 / 32)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (43 / 128), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (21 / 64), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (9 / 64) false))
          (Tree.witness (-96 / 73) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (7 / 48) false)))
            (Tree.witness (9 / 64) false))
          (Tree.witness (-96 / 73) false)))
      (Tree.witness (9 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-13 / 48) true))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-192 / 145) false)))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (-61 / 96) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (89 / 128), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (89 / 128), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (89 / 128), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (89 / 128), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-13 / 48) true))
            (Tree.witness (-192 / 145) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-41 / 64) true)))))
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-13 / 48) true)))
            (Tree.witness (-192 / 145) false)))))
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-192 / 145) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-192 / 145) false))
          (Tree.witness (192 / 43) true))
        (Tree.witness (-61 / 96) true))
      (Tree.witness (192 / 43) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (9 / 64) false))))
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-41 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-31 / 48) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-13 / 48) true))))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-53 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-61 / 96) true))
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (9 / 64) false)
                      (Tree.witness (-192 / 145) false))
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.witness (-41 / 64) true)))
                  (Tree.witness (9 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (192 / 43) true))))))
          (Tree.witness (192 / 43) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-31 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-61 / 96) true))))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-41 / 64) true))))
    (Tree.split
      (Tree.witness (-41 / 64) true)
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-31 / 48) true)
                          (Tree.witness (-53 / 192) true))
                        (Tree.split
                          (Tree.witness (-41 / 64) true)
                          (Tree.witness (-53 / 192) true)))
                      (Tree.witness (-41 / 64) true))
                    (Tree.witness (-41 / 64) true))))
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-61 / 96) true))
                    (Tree.witness (-61 / 96) true)))))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-61 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRLTree : Tree :=
  (Tree.witness (-192 / 145) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-4 / 3) false))
      (Tree.witness (-96 / 73) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 145) false))
              (Tree.witness (192 / 43) true))))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 145) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 145) false))))))
      (Tree.witness (-96 / 73) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-13 / 48) true))))))
      (Tree.witness (9 / 64) false))
    (Tree.witness (-4 / 3) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.witness (-96 / 73) false)))
        (Tree.witness (13 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (9 / 64) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (192 / 43) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (9 / 64) false)))
              (Tree.witness (9 / 64) false)))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (192 / 43) true))
              (Tree.witness (9 / 64) false))))))
    (Tree.split
      (Tree.witness (13 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (9 / 64) false)))
              (Tree.witness (9 / 64) false))))
        (Tree.witness (13 / 96) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.split
                      (Tree.witness (9 / 64) false)
                      (Tree.witness (-41 / 64) true)))))
              (Tree.witness (-4 / 3) false))
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-41 / 64) true)))
              (Tree.witness (-4 / 3) false))
            (Tree.witness (-31 / 48) true)))))
    (Tree.witness (-4 / 3) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (73 / 128), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (73 / 128), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-41 / 128), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-41 / 128), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRRTree : Tree :=
  (Tree.witness (-96 / 73) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 145) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-4 / 3) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRLTree : Tree :=
  (Tree.witness (-9 / 32) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (192 / 43) true)))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 145) false)
                          (Tree.split
                            (Tree.witness (-53 / 192) true)
                            (Tree.witness (-41 / 64) true)))
                        (Tree.witness (-9 / 32) true))))
                  (Tree.witness (192 / 43) true)))
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-192 / 145) false))
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-4 / 3) false)
                        (Tree.witness (-9 / 32) true))
                      (Tree.split
                        (Tree.witness (-4 / 3) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (-4 / 3) false)
                        (Tree.witness (192 / 43) true))))))
              (Tree.witness (-9 / 32) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-13 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-192 / 145) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-13 / 48) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (192 / 43) true))
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (48 / 11) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.witness (192 / 43) true))))
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-13 / 48) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-13 / 48) true))
                (Tree.witness (-192 / 145) false)))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-192 / 145) false)))
                      (Tree.witness (9 / 64) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-53 / 192) true))
                  (Tree.witness (-4 / 3) false)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (23 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (23 / 64), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (45 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (45 / 64), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 145) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (-61 / 96) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (192 / 43) true))))
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-4 / 3) false))))))
            (Tree.witness (-192 / 145) false))))
      (Tree.witness (-55 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-53 / 192) true))
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-4 / 3) false)))))
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-96 / 73) false))))
      (Tree.witness (-55 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (37 / 64), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (37 / 64), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (13 / 96) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-64 / 49) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (9 / 64) false)))
            (Tree.witness (9 / 64) false))
          (Tree.witness (-96 / 73) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-192 / 145) false)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
                        (Tree.split
                          (Tree.witness (-4 / 3) false)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (-13 / 48) true)
                              (Tree.witness (-4 / 3) false))))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (13 / 96) false))
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRRTree : Tree :=
  (Tree.witness (-4 / 3) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRRRL

end CFM.Six.PhaseCover
