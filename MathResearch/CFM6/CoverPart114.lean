module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4RRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (71 / 192) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (31 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.split
                (Tree.witness (-103 / 192) true)
                (Tree.witness (35 / 96) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.witness (-55 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (73 / 192) false)
                    (Tree.split
                      (Tree.witness (-53 / 96) true)
                      (Tree.split
                        (Tree.witness (73 / 192) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) true)
                            (Tree.witness (-109 / 192) true))
                          (Tree.witness (35 / 96) false)))))
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (65 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 24) true)
                    (Tree.split
                      (Tree.witness (-107 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-101 / 192) true)
                          (Tree.witness (64 / 43) false))
                        (Tree.witness (-13 / 24) true))))
                  (Tree.witness (-19 / 32) true))
                (Tree.split
                  (Tree.witness (64 / 41) false)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 96) false)
          (Tree.split
            (Tree.witness (59 / 192) false)
            (Tree.split
              (Tree.witness (59 / 192) false)
              (Tree.witness (192 / 131) false))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover4RRLRRLL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover4RRLRRLLTree (by decide +kernel)

private def cover4RRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (71 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-96 / 31) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-192 / 61) false)
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.witness (21 / 64) false))

private theorem cover4RRLRRLRL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover4RRLRRLRLTree (by decide +kernel)

private def cover4RRLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (71 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 96) false)
                (Tree.witness (-25 / 48) true))
              (Tree.split
                (Tree.witness (37 / 96) false)
                (Tree.split
                  (Tree.witness (-1 / 2) true)
                  (Tree.witness (25 / 64) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 48) true)
                  (Tree.witness (35 / 96) false))
                (Tree.witness (-17 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 5) false)
                  (Tree.witness (23 / 64) false))
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.witness (192 / 133) false)))))
          (Tree.witness (-35 / 64) true))
        (Tree.witness (71 / 192) false)))
    (Tree.split
      (Tree.witness (35 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 17) false)
                    (Tree.witness (-97 / 192) true))
                  (Tree.witness (73 / 192) false)))
              (Tree.split
                (Tree.witness (3 / 8) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 32) false)
                    (Tree.witness (-32 / 23) true))
                  (Tree.witness (3 / 8) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 96) false)
                (Tree.split
                  (Tree.witness (-96 / 71) true)
                  (Tree.split
                    (Tree.witness (19 / 48) false)
                    (Tree.witness (-192 / 53) false))))
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.split
                  (Tree.witness (-64 / 49) true)
                  (Tree.witness (73 / 192) false)))))
          (Tree.witness (-96 / 29) false))
        (Tree.witness (35 / 96) false))))

private theorem cover4RRLRRLRRLLL : Exterior false true true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover4RRLRRLRRLLLTree (by decide +kernel)

private def cover4RRLRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (73 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (71 / 192) false)))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (-192 / 61) false))
        (Tree.witness (11 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-33 / 64) true)
                      (Tree.witness (-50000000 / 38852541) true))
                    (Tree.witness (-53 / 96) true))
                  (Tree.witness (73 / 192) false))
                (Tree.witness (-25 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (3 / 8) false))
                (Tree.split
                  (Tree.witness (-96 / 73) true)
                  (Tree.witness (32 / 23) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-64 / 49) true)
                    (Tree.split
                      (Tree.witness (-107 / 192) true)
                      (Tree.witness (-48 / 37) true))))
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.witness (96 / 65) false)))
              (Tree.witness (-64 / 49) true)))
          (Tree.witness (-13 / 24) true))
        (Tree.split
          (Tree.witness (16 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (11 / 32) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (21 / 64) false)
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (21 / 64) false))))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 8) false)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-192 / 61) false))
        (Tree.witness (11 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) true)
          (Tree.witness (-24 / 7) false))
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 96) false)
                (Tree.witness (16 / 11) false))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.split
            (Tree.witness (11 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (21 / 64) false)
                (Tree.split
                  (Tree.witness (-24 / 17) true)
                  (Tree.witness (21 / 64) false)))
              (Tree.split
                (Tree.witness (21 / 64) false)
                (Tree.witness (-64 / 45) true))))))))

private theorem cover4RRLRRLRRLLR : Exterior false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover4RRLRRLRRLLRTree (by decide +kernel)


private theorem cover4RRLRRLRRLL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RRLRRLRRLLL) (hr.symm ▸ cover4RRLRRLRRLLR)

private def cover4RRLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-37 / 64) true)
      (Tree.witness (-192 / 53) false))
    (Tree.split
      (Tree.witness (-19 / 32) true)
      (Tree.witness (-192 / 53) false)))

private theorem cover4RRLRRLRRLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover4RRLRRLRRLRTree (by decide +kernel)


private theorem cover4RRLRRLRRL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4RRLRRLRRLL) (hr.symm ▸ cover4RRLRRLRRLR)

private def cover4RRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (65 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (61 / 192) false)
          (Tree.witness (192 / 139) false))
        (Tree.witness (23 / 64) false)))
    (Tree.witness (9 / 32) false))

private theorem cover4RRLRRLRRR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover4RRLRRLRRRTree (by decide +kernel)


private theorem cover4RRLRRLRR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4RRLRRLRRL) (hr.symm ▸ cover4RRLRRLRRR)


private theorem cover4RRLRRLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4RRLRRLRL) (hr.symm ▸ cover4RRLRRLRR)


private theorem cover4RRLRRL : Exterior false true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4RRLRRLL) (hr.symm ▸ cover4RRLRRLR)

private def cover4RRLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-113 / 192) true)
      (Tree.split
        (Tree.witness (-35 / 64) true)
        (Tree.witness (65 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (73 / 192) false)
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (19 / 48) false)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (23 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 48) false)
                    (Tree.witness (-19 / 32) true))
                  (Tree.witness (35 / 96) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-55 / 96) true))
                  (Tree.witness (71 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (71 / 192) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (3 / 8) false)))))
          (Tree.witness (-113 / 192) true))
        (Tree.witness (17 / 48) false))))

private theorem cover4RRLRRRLLLLL : Exterior false true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover4RRLRRRLLLLLTree (by decide +kernel)

private def cover4RRLRRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.split
              (Tree.witness (-53 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 192) false)
                  (Tree.witness (-115 / 192) true))
                (Tree.split
                  (Tree.witness (19 / 48) false)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (71 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-35 / 64) true)
                    (Tree.split
                      (Tree.witness (-35 / 64) true)
                      (Tree.split
                        (Tree.witness (-103 / 192) true)
                        (Tree.witness (-50000000 / 38852541) true))))
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (71 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 32) true)
                    (Tree.witness (192 / 113) false))
                  (Tree.witness (-55 / 96) true))
                (Tree.witness (73 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.witness (71 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 103) false)
                  (Tree.witness (-55 / 96) true))
                (Tree.witness (73 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 24) true)
                        (Tree.witness (16 / 9) false))
                      (Tree.witness (-50000000 / 38852541) true))
                    (Tree.split
                      (Tree.witness (192 / 107) false)
                      (Tree.witness (-50000000 / 38852541) true)))
                  (Tree.witness (-109 / 192) true))
                (Tree.split
                  (Tree.witness (96 / 55) false)
                  (Tree.witness (-29 / 48) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-35 / 64) true))
                (Tree.split
                  (Tree.witness (96 / 53) false)
                  (Tree.witness (-55 / 96) true))))))
        (Tree.witness (-115 / 192) true))
      (Tree.witness (71 / 192) false)))

private theorem cover4RRLRRRLLLLRL : Exterior false true true (⟨(3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover4RRLRRRLLLLRLTree (by decide +kernel)

private def cover4RRLRRRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 192) false)
            (Tree.split
              (Tree.witness (-31 / 192) false)
              (Tree.witness (73 / 192) false)))
          (Tree.witness (-1 / 6) false))
        (Tree.witness (-17 / 96) false))
      (Tree.witness (-115 / 192) true))
    (Tree.split
      (Tree.witness (37 / 96) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover4RRLRRRLLLLRRL : Exterior false true true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover4RRLRRRLLLLRRLTree (by decide +kernel)

private def cover4RRLRRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-9 / 16) true))
              (Tree.witness (37 / 96) false))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (64 / 39) false)
                (Tree.witness (-107 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (25 / 64) false))
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (77 / 192) false)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-64 / 55) true))
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (-17 / 96) false))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-109 / 192) true)
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.witness (-55 / 96) true))
                      (Tree.witness (-50000000 / 38852541) true))
                    (Tree.witness (-50000000 / 38852541) true))))))
          (Tree.witness (-50000000 / 38852541) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-115 / 192) true)
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 145) true)
              (Tree.witness (-115 / 192) true))))
        (Tree.split
          (Tree.witness (-109 / 192) true)
          (Tree.split
            (Tree.witness (-19 / 96) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (71 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (73 / 192) false)
            (Tree.witness (8 / 5) false))
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.witness (-192 / 161) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-50000000 / 38852541) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-5 / 8) true)))))))

private theorem cover4RRLRRRLLLLRRR : Exterior false true true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover4RRLRRRLLLLRRRTree (by decide +kernel)


private theorem cover4RRLRRRLLLLRR : Exterior false true true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover4RRLRRRLLLLRRL) (hr.symm ▸ cover4RRLRRRLLLLRRR)


private theorem cover4RRLRRRLLLLR : Exterior false true true (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4RRLRRRLLLLRL) (hr.symm ▸ cover4RRLRRRLLLLRR)


private theorem cover4RRLRRRLLLL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RRLRRRLLLLL) (hr.symm ▸ cover4RRLRRRLLLLR)

private def cover4RRLRRRLLLRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover4RRLRRRLLLR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover4RRLRRRLLLRTree (by decide +kernel)


private theorem cover4RRLRRRLLL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4RRLRRRLLLL) (hr.symm ▸ cover4RRLRRRLLLR)

private def cover4RRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (23 / 64) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover4RRLRRRLLR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover4RRLRRRLLRTree (by decide +kernel)


private theorem cover4RRLRRRLL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4RRLRRRLLL) (hr.symm ▸ cover4RRLRRRLLR)

private def cover4RRLRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 32) true)
        (Tree.witness (17 / 48) false))
      (Tree.split
        (Tree.witness (-35 / 64) true)
        (Tree.split
          (Tree.witness (64 / 39) false)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (23 / 64) false))
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.split
                    (Tree.witness (192 / 115) false)
                    (Tree.witness (-19 / 32) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (71 / 192) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-9 / 16) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) true)
                  (Tree.split
                    (Tree.witness (48 / 29) false)
                    (Tree.witness (-37 / 64) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (48 / 31) false)))
              (Tree.witness (-50000000 / 38852541) true)))
          (Tree.witness (-109 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 64) false)
            (Tree.split
              (Tree.witness (64 / 41) false)
              (Tree.split
                (Tree.witness (23 / 64) false)
                (Tree.witness (96 / 61) false))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (192 / 127) false))
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.witness (48 / 31) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) true)
                  (Tree.witness (192 / 119) false))
                (Tree.witness (-17 / 32) true))
              (Tree.witness (-96 / 73) true)))
          (Tree.witness (-109 / 192) true))
        (Tree.split
          (Tree.witness (192 / 121) false)
          (Tree.witness (-29 / 48) true)))))

private theorem cover4RRLRRRLRLLL : Exterior false true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover4RRLRRRLRLLLTree (by decide +kernel)

private def cover4RRLRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 55) false)
                  (Tree.witness (-9 / 16) true))
                (Tree.witness (96 / 59) false))
              (Tree.split
                (Tree.witness (-192 / 145) true)
                (Tree.witness (192 / 113) false))))
          (Tree.split
            (Tree.witness (192 / 113) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) true)
                (Tree.witness (64 / 37) false))
              (Tree.witness (192 / 113) false))))
        (Tree.witness (-37 / 64) true))
      (Tree.split
        (Tree.witness (192 / 115) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 119) false)
        (Tree.witness (-37 / 64) true))
      (Tree.split
        (Tree.witness (32 / 19) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover4RRLRRRLRLLRL : Exterior false true true (⟨(3 / 4), (1), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover4RRLRRRLRLLRLTree (by decide +kernel)

private def cover4RRLRRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-9 / 16) true)
                    (Tree.split
                      (Tree.witness (-109 / 192) true)
                      (Tree.witness (-50000000 / 38852541) true)))))
              (Tree.witness (-96 / 73) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-9 / 16) true))
              (Tree.witness (-192 / 143) true)))
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.witness (-192 / 145) true))))
      (Tree.split
        (Tree.witness (192 / 125) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (61 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.witness (-64 / 49) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (1 / 3) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.witness (32 / 21) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.witness (-50000000 / 38852541) true))
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (11 / 32) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (192 / 121) false)
                  (Tree.witness (-60607241 / 100000000) true))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 71) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.witness (-96 / 71) true))
          (Tree.witness (-192 / 139) true)))
      (Tree.split
        (Tree.witness (96 / 59) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (64 / 43) false))
              (Tree.witness (192 / 131) false)))
          (Tree.split
            (Tree.witness (192 / 125) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) true)
                (Tree.witness (192 / 125) false))
              (Tree.witness (192 / 127) false)))))))

private theorem cover4RRLRRRLRLLRR : Exterior false true true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover4RRLRRRLRLLRRTree (by decide +kernel)


private theorem cover4RRLRRRLRLLR : Exterior false true true (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (0), (1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(3 / 4), (1), (1 / 4), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover4RRLRRRLRLLRL) (hr.symm ▸ cover4RRLRRRLRLLRR)


private theorem cover4RRLRRRLRLL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RRLRRRLRLLL) (hr.symm ▸ cover4RRLRRRLRLLR)

private def cover4RRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.witness (-19 / 32) true))))

private theorem cover4RRLRRRLRLR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover4RRLRRRLRLRTree (by decide +kernel)


private theorem cover4RRLRRRLRL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4RRLRRRLRLL) (hr.symm ▸ cover4RRLRRRLRLR)

private def cover4RRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (59 / 192) false)
          (Tree.witness (96 / 65) false))
        (Tree.split
          (Tree.witness (1 / 3) false)
          (Tree.witness (96 / 65) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (137 / 192) true)
              (Tree.witness (55 / 192) false))
            (Tree.witness (59 / 192) false))
          (Tree.witness (133 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 61) false)
              (Tree.witness (21 / 64) false))
            (Tree.witness (32 / 23) false))
          (Tree.witness (3 / 2) false))))
    (Tree.witness (-43 / 64) true))

private theorem cover4RRLRRRLRR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover4RRLRRRLRRTree (by decide +kernel)


private theorem cover4RRLRRRLR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4RRLRRRLRL) (hr.symm ▸ cover4RRLRRRLRR)


private theorem cover4RRLRRRL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4RRLRRRLL) (hr.symm ▸ cover4RRLRRRLR)

private def cover4RRLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 48) false)
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-37 / 192) false))))
        (Tree.witness (23 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 71) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-16 / 5) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 5) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (23 / 64) false))
                (Tree.witness (-50000000 / 38852541) true)))))
        (Tree.witness (17 / 48) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.witness (37 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 192) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-5 / 24) false)))
              (Tree.witness (-64 / 49) true))))
        (Tree.witness (23 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.witness (-64 / 19) false)
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.witness (17 / 48) false))))

private theorem cover4RRLRRRRLLLL : Exterior false true true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover4RRLRRRRLLLLTree (by decide +kernel)

private def cover4RRLRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 192) false)
        (Tree.split
          (Tree.witness (37 / 96) false)
          (Tree.witness (-11 / 48) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (-13 / 64) false))
                (Tree.witness (-96 / 73) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-192 / 145) true)))
        (Tree.split
          (Tree.witness (-192 / 173) true)
          (Tree.split
            (Tree.witness (67 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (65 / 192) false)))
              (Tree.split
                (Tree.witness (-15 / 64) false)
                (Tree.witness (-50000000 / 38852541) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.witness (-23 / 96) false)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.witness (11 / 32) false)
            (Tree.witness (-50000000 / 38852541) true))))))

private theorem cover4RRLRRRRLLLR : Exterior false true true (⟨(3 / 4), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(3 / 4), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover4RRLRRRRLLLRTree (by decide +kernel)


private theorem cover4RRLRRRRLLL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 2), (3 / 4), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(3 / 4), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover4RRLRRRRLLLL) (hr.symm ▸ cover4RRLRRRRLLLR)

private def cover4RRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-96 / 29) false)
          (Tree.witness (-61 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-32 / 9) false))
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.split
                  (Tree.witness (-11 / 48) false)
                  (Tree.witness (-192 / 145) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-23 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 35) true)
            (Tree.witness (-32 / 9) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-96 / 73) true)
                    (Tree.witness (5 / 16) false))))
              (Tree.witness (-47 / 192) false))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover4RRLRRRRLLR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover4RRLRRRRLLRTree (by decide +kernel)


private theorem cover4RRLRRRRLL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4RRLRRRRLLL) (hr.symm ▸ cover4RRLRRRRLLR)

private def cover4RRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (11 / 32) false)
      (Tree.split
        (Tree.witness (71 / 192) false)
        (Tree.witness (23 / 64) false)))
    (Tree.split
      (Tree.witness (-73 / 96) true)
      (Tree.split
        (Tree.witness (-151 / 192) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (61 / 192) false)
              (Tree.witness (-53 / 64) true))
            (Tree.witness (-91 / 96) true))))))

private theorem cover4RRLRRRRLR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover4RRLRRRRLRTree (by decide +kernel)


private theorem cover4RRLRRRRL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4RRLRRRRLL) (hr.symm ▸ cover4RRLRRRRLR)

private def cover4RRLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-64 / 19) false)
              (Tree.witness (-192 / 143) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.split
              (Tree.witness (21 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (61 / 192) false)))
                (Tree.split
                  (Tree.witness (1 / 3) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (61 / 192) false)))))))
        (Tree.split
          (Tree.witness (-32 / 23) true)
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 32) true)
                    (Tree.witness (61 / 192) false))
                  (Tree.witness (-113 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 35) true)
                    (Tree.witness (61 / 192) false))
                  (Tree.split
                    (Tree.witness (-32 / 23) true)
                    (Tree.witness (192 / 139) false))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 139) true)
                    (Tree.split
                      (Tree.witness (3 / 2) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-32 / 23) true)
                    (Tree.witness (16 / 11) false)))
                (Tree.witness (-48 / 35) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.witness (67 / 192) false)))
        (Tree.witness (-192 / 139) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (21 / 64) false))
                  (Tree.split
                    (Tree.witness (-64 / 49) true)
                    (Tree.witness (11 / 32) false)))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.witness (65 / 192) false)))
                  (Tree.witness (-64 / 49) true))
                (Tree.witness (-50000000 / 38852541) true)))))
        (Tree.witness (-192 / 137) true))
      (Tree.witness (-50000000 / 38852541) true)))

private theorem cover4RRLRRRRRLL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover4RRLRRRRRLLTree (by decide +kernel)

private def cover4RRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 29) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (-109 / 192) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 59) false)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 16) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-48 / 13) false))
                (Tree.witness (-96 / 25) false)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-4) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 47) true)
                    (Tree.witness (-127 / 192) true))
                  (Tree.witness (-192 / 137) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-192 / 133) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-96 / 67) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 139) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-4 / 3) true)
                    (Tree.witness (5 / 16) false))
                  (Tree.witness (-96 / 71) true))
                (Tree.witness (-96 / 73) true))
              (Tree.witness (-4 / 3) true))
            (Tree.split
              (Tree.witness (-64 / 17) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 133) true)))))
        (Tree.witness (-192 / 131) true))))

private theorem cover4RRLRRRRRLR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover4RRLRRRRRLRTree (by decide +kernel)


private theorem cover4RRLRRRRRL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4RRLRRRRRLL) (hr.symm ▸ cover4RRLRRRRRLR)

private def cover4RRLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 32) false)
        (Tree.witness (192 / 139) false))
      (Tree.split
        (Tree.witness (65 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (31 / 96) false)
              (Tree.witness (-64 / 47) true)))
          (Tree.witness (64 / 47) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (61 / 192) false)
              (Tree.split
                (Tree.witness (11 / 32) false)
                (Tree.witness (-50000000 / 38852541) true))))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.witness (29 / 96) false)))
        (Tree.witness (64 / 45) false))
      (Tree.witness (-64 / 49) true)))

private theorem cover4RRLRRRRRRL : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover4RRLRRRRRRLTree (by decide +kernel)

private def cover4RRLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-45 / 64) true)
        (Tree.split
          (Tree.witness (-127 / 192) true)
          (Tree.witness (25 / 96) false)))
      (Tree.split
        (Tree.witness (55 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 24) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (55 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 137) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (9 / 32) false)))
                (Tree.split
                  (Tree.witness (55 / 192) false)
                  (Tree.witness (-192 / 133) true))))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (17 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (59 / 192) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (53 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (29 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 45) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (96 / 71) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (32 / 23) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 67) true)
                    (Tree.witness (29 / 96) false))
                  (Tree.split
                    (Tree.witness (-64 / 45) true)
                    (Tree.witness (192 / 139) false)))))
            (Tree.witness (-45 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (53 / 192) false)
              (Tree.witness (4 / 3) false))
            (Tree.witness (-47 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 16) false)
            (Tree.witness (-67 / 96) true))
          (Tree.witness (9 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 192) false)
                  (Tree.witness (-96 / 67) true))
                (Tree.witness (-64 / 47) true))
              (Tree.witness (-48 / 35) true))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.witness (-96 / 67) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 32) false)
              (Tree.witness (-192 / 137) true))
            (Tree.split
              (Tree.witness (49 / 192) false)
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (9 / 32) false))))))))

private theorem cover4RRLRRRRRRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover4RRLRRRRRRRTree (by decide +kernel)


private theorem cover4RRLRRRRRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover4RRLRRRRRRL) (hr.symm ▸ cover4RRLRRRRRRR)


private theorem cover4RRLRRRRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover4RRLRRRRRL) (hr.symm ▸ cover4RRLRRRRRR)


private theorem cover4RRLRRRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover4RRLRRRRL) (hr.symm ▸ cover4RRLRRRRR)


private theorem cover4RRLRRR : Exterior false true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover4RRLRRRL) (hr.symm ▸ cover4RRLRRRR)


private theorem cover4RRLRR : Exterior false true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover4RRLRRL) (hr.symm ▸ cover4RRLRRR)

public theorem cover4RRLRR_checked : Exterior false true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover4RRLRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (29 / 192) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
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
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (15679283 / 100000000) false)))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-48 / 37) false))))))
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (192 / 41) true))))
              (Tree.witness (29 / 192) false)))
          (Tree.witness (192 / 41) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (192 / 41) true))
        (Tree.witness (29 / 192) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (269 / 512), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (269 / 512), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.witness (-119 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (35 / 128), (141 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (35 / 128), (141 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLRL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (29 / 192) false)))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-59 / 96) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-48 / 37) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false)))))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-48 / 37) false))
                (Tree.witness (-48 / 37) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (29 / 192) false))
          (Tree.witness (192 / 41) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLRR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-179 / 1024), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) 0 = (⟨(-179 / 1024), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (35 / 128), (71 / 256)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (35 / 128), (141 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (35 / 128), (71 / 256)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (141 / 512), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (35 / 128), (71 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (29 / 192) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-48 / 37) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (311 / 512), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (311 / 512), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (311 / 512), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (311 / 512), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (269 / 512), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (269 / 512), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-189 / 512), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-189 / 512), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (29 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (29 / 192) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (192 / 41) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (29 / 192) false)))
                  (Tree.witness (29 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-59 / 96) true)
                            (Tree.witness (-17 / 64) true)))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-59 / 96) true)
                            (Tree.split
                              (Tree.witness (-119 / 192) true)
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.witness (-59 / 96) true)))
                      (Tree.witness (-59 / 96) true)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.split
                          (Tree.witness (29 / 192) false)
                          (Tree.witness (-59 / 96) true)))
                      (Tree.witness (29 / 192) false)))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-59 / 96) true)))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.witness (-59 / 96) true))))
        (Tree.witness (29 / 192) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-48 / 37) false))))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRRRTree : Tree :=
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
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true))
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (192 / 41) true)))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (-59 / 96) true))
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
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
                          (Tree.witness (-17 / 64) true)
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.split
                              (Tree.witness (-59 / 96) true)
                              (Tree.witness (-1638027 / 6250000) true)))))
                      (Tree.witness (29 / 192) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-95 / 256), (-47 / 128), (67 / 128), (135 / 256), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLRRRRRLR
private def cover5RLRRRLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-47 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-43 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-25 / 96) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-25 / 96) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (35 / 192) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-43 / 192) true))
            (Tree.split
              (Tree.witness (-1 / 4) true)
              (Tree.witness (-23 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (17 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5RLRRRLLLLLLLL : Exterior false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5RLRRRLLLLLLLLTree (by decide +kernel)

private def cover5RLRRRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 15) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 91) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 29) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-7 / 24) true)))
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.witness (-192 / 85) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-29 / 96) true))
              (Tree.witness (-64 / 29) true))
            (Tree.witness (-32 / 15) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.witness (25 / 192) false)))))
      (Tree.witness (-5 / 16) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 83) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-192 / 83) true)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-16 / 7) true)))
        (Tree.split
          (Tree.witness (-192 / 85) true)
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-192 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 17) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-96 / 7) false))
            (Tree.witness (-12) false))))))

private theorem cover5RLRRRLLLLLLLR : Exterior false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5RLRRRLLLLLLLRTree (by decide +kernel)


private theorem cover5RLRRRLLLLLLL : Exterior false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLLLLLLLL) (hr.symm ▸ cover5RLRRRLLLLLLLR)

private def cover5RLRRRLLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (11 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (48 / 23) false))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (96 / 47) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (2) false))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (96 / 47) false)
          (Tree.split
            (Tree.witness (-35 / 96) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5RLRRRLLLLLLRLL : Exterior false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover5RLRRRLLLLLLRLLTree (by decide +kernel)

private def cover5RLRRRLLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 33) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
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
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (32 / 17) false))
            (Tree.witness (31 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 25) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5RLRRRLLLLLLRLR : Exterior false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 cover5RLRRRLLLLLLRLRTree (by decide +kernel)


private theorem cover5RLRRRLLLLLLRL : Exterior false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLLLLLLRLL) (hr.symm ▸ cover5RLRRRLLLLLLRLR)

private def cover5RLRRRLLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.split
            (Tree.witness (-47 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 11) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-17 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-89 / 192) true)
            (Tree.witness (1 / 8) false))
          (Tree.witness (-95 / 192) true)))
      (Tree.witness (7 / 64) false))
    (Tree.split
      (Tree.witness (-3 / 8) true)
      (Tree.split
        (Tree.witness (-1 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (19 / 192) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-15 / 32) true)))))

private theorem cover5RLRRRLLLLLLRRL : Exterior false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover5RLRRRLLLLLLRRLTree (by decide +kernel)

private def cover5RLRRRLLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 83) true)
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-192 / 83) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-101 / 192) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (1 / 8) false))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5RLRRRLLLLLLRRRL : Exterior false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 cover5RLRRRLLLLLLRRRLTree (by decide +kernel)

private def cover5RLRRRLLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-67 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-32 / 13) true)
                (Tree.witness (25 / 192) false)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (23 / 192) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (25 / 192) false))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (5 / 48) false))
              (Tree.witness (3 / 32) false))
            (Tree.witness (-3 / 8) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-61 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-21 / 64) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.witness (-25 / 64) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.witness (17 / 192) false)))))))

private theorem cover5RLRRRLLLLLLRRRR : Exterior false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 cover5RLRRRLLLLLLRRRRTree (by decide +kernel)


private theorem cover5RLRRRLLLLLLRRR : Exterior false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLLLLLLRRRL) (hr.symm ▸ cover5RLRRRLLLLLLRRRR)


private theorem cover5RLRRRLLLLLLRR : Exterior false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLLLLLLRRL) (hr.symm ▸ cover5RLRRRLLLLLLRRR)


private theorem cover5RLRRRLLLLLLR : Exterior false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLLLLLLRL) (hr.symm ▸ cover5RLRRRLLLLLLRR)


private theorem cover5RLRRRLLLLLL : Exterior false true false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLLLLLLL) (hr.symm ▸ cover5RLRRRLLLLLLR)

private def cover5RLRRRLLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-192 / 23) false))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 7) false)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-32 / 3) false)
                  (Tree.split
                    (Tree.witness (96 / 49) false)
                    (Tree.witness (-48 / 5) false))))))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-48 / 5) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 95) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-192 / 19) false)))
                  (Tree.witness (192 / 97) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-19 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 47) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (2) false))
                (Tree.witness (192 / 97) false)))
            (Tree.witness (-32 / 3) false))
          (Tree.witness (-64 / 7) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 95) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (96 / 49) false)))
          (Tree.split
            (Tree.witness (7 / 64) false)
            (Tree.witness (1 / 8) false))))))

private theorem cover5RLRRRLLLLLRLLL : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover5RLRRRLLLLLRLLLTree (by decide +kernel)

private def cover5RLRRRLLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.witness (-32 / 3) false)))
            (Tree.witness (31 / 192) false))
          (Tree.witness (-192 / 19) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 33) false)
                      (Tree.witness (31 / 192) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (64 / 33) false)
                    (Tree.witness (1 / 6) false)))
                (Tree.witness (35 / 192) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-12) false)))
      (Tree.split
        (Tree.witness (-32 / 3) false)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5RLRRRLLLLLRLLR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 cover5RLRRRLLLLLRLLRTree (by decide +kernel)


private theorem cover5RLRRRLLLLLRLL : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLLLLLRLLL) (hr.symm ▸ cover5RLRRRLLLLLRLLR)

private def cover5RLRRRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 19) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.witness (-192 / 19) false))
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.witness (-48 / 5) false))))
        (Tree.witness (-48 / 5) false)))
    (Tree.witness (-192 / 19) false))

private theorem cover5RLRRRLLLLLRLR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5RLRRRLLLLLRLRTree (by decide +kernel)


private theorem cover5RLRRRLLLLLRL : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLLLLLRLL) (hr.symm ▸ cover5RLRRRLLLLLRLR)

private def cover5RLRRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 25) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (5 / 48) false)))))
            (Tree.split
              (Tree.witness (64 / 31) false)
              (Tree.witness (19 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 95) false)
              (Tree.witness (3 / 32) false))
            (Tree.witness (5 / 48) false))))
      (Tree.witness (1 / 6) false))
    (Tree.split
      (Tree.witness (19 / 192) false)
      (Tree.witness (5 / 48) false)))

private theorem cover5RLRRRLLLLLRR : Exterior false true false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5RLRRRLLLLLRRTree (by decide +kernel)


private theorem cover5RLRRRLLLLLR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLLLLLRL) (hr.symm ▸ cover5RLRRRLLLLLRR)


private theorem cover5RLRRRLLLLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLLLLLL) (hr.symm ▸ cover5RLRRRLLLLLR)

private def cover5RLRRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 109) false)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-67 / 192) true)))

private theorem cover5RLRRRLLLLRL : Exterior false true false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover5RLRRRLLLLRLTree (by decide +kernel)

private def cover5RLRRRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (48 / 25) false))
                (Tree.witness (32 / 17) false))
              (Tree.witness (24 / 13) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-64 / 5) false)))
        (Tree.split
          (Tree.witness (64 / 33) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 17) false))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1 / 3) true))

private theorem cover5RLRRRLLLLRRLLL : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (1 / 2), (1)⟩ : Box) 4 cover5RLRRRLLLLRRLLLTree (by decide +kernel)

private def cover5RLRRRLLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (32 / 17) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-96 / 7) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 33) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (192 / 101) false)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (37 / 192) false)
                    (Tree.witness (-49 / 192) true))
                  (Tree.witness (35 / 192) false)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-12) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 103) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (64 / 35) false))
                (Tree.split
                  (Tree.witness (-12) false)
                  (Tree.witness (192 / 103) false))))
            (Tree.witness (-192 / 13) false))
          (Tree.witness (-192 / 17) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 103) false)
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.witness (16 / 9) false)))
          (Tree.witness (-96 / 7) false))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (96 / 53) false))
              (Tree.witness (-5 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (61 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 11) false))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (17 / 48) false)
                  (Tree.witness (16 / 9) false)))))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.witness (192 / 107) false)
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.witness (-16) false)
              (Tree.witness (-1 / 3) true)))))))

private theorem cover5RLRRRLLLLRRLLR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) 4 cover5RLRRRLLLLRRLLRTree (by decide +kernel)


private theorem cover5RLRRRLLLLRRLL : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLLLLRRLLL) (hr.symm ▸ cover5RLRRRLLLLRRLLR)

private def cover5RLRRRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1 / 3) true)
    (Tree.split
      (Tree.witness (-192 / 13) false)
      (Tree.witness (-21 / 64) true)))

private theorem cover5RLRRRLLLLRRLR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 cover5RLRRRLLLLRRLRTree (by decide +kernel)


private theorem cover5RLRRRLLLLRRL : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLLLLRRLL) (hr.symm ▸ cover5RLRRRLLLLRRLR)

private def cover5RLRRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.witness (48 / 25) false))
          (Tree.witness (32 / 17) false))
        (Tree.witness (-17 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 109) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 17) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-12) false)
                      (Tree.witness (192 / 103) false))
                    (Tree.witness (-12) false))
                  (Tree.witness (64 / 35) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 13) false)
                      (Tree.witness (192 / 107) false))
                    (Tree.witness (-192 / 13) false)))))
            (Tree.witness (96 / 53) false)))
        (Tree.witness (12 / 7) false)))
    (Tree.split
      (Tree.witness (-23 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.split
                  (Tree.witness (-96 / 7) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-17 / 48) true)))
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.split
                  (Tree.witness (17 / 192) false)
                  (Tree.witness (-19 / 48) true)))))
          (Tree.split
            (Tree.witness (-64 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 96) false)
                  (Tree.witness (-23 / 64) true))
                (Tree.witness (5 / 48) false))
              (Tree.witness (5 / 64) false))))
        (Tree.witness (-67 / 192) true))))

private theorem cover5RLRRRLLLLRRR : Exterior false true false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover5RLRRRLLLLRRRTree (by decide +kernel)


private theorem cover5RLRRRLLLLRR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLLLLRRL) (hr.symm ▸ cover5RLRRRLLLLRRR)


private theorem cover5RLRRRLLLLR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLLLLRL) (hr.symm ▸ cover5RLRRRLLLLRR)


private theorem cover5RLRRRLLLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLLLLL) (hr.symm ▸ cover5RLRRRLLLLR)

private def cover5RLRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-25 / 96) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-96 / 7) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true)))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (1 / 6) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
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
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5RLRRRLLLRL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover5RLRRRLLLRLTree (by decide +kernel)

private def cover5RLRRRLLLRRLTree : Tree :=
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
                  (Tree.witness (24 / 13) false)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-25 / 96) true))
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5RLRRRLLLRRL : Exterior false true false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover5RLRRRLLLRRLTree (by decide +kernel)

private def cover5RLRRRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (-49 / 192) true)))
          (Tree.split
            (Tree.witness (-192 / 11) false)
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (-192 / 13) false))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 64) false)
              (Tree.witness (-16) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (13 / 48) false)
                      (Tree.witness (16 / 9) false))
                    (Tree.witness (64 / 37) false))
                  (Tree.witness (64 / 37) false))
                (Tree.witness (13 / 64) false))
              (Tree.witness (-64 / 3) false)))))
      (Tree.witness (13 / 64) false))
    (Tree.witness (-192 / 7) false))

private theorem cover5RLRRRLLLRRRL : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover5RLRRRLLLRRRLTree (by decide +kernel)

private def cover5RLRRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.witness (29 / 192) false)))
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (12 / 7) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (192 / 113) false))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 55) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-96 / 5) false))
                  (Tree.witness (32 / 19) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-32) false)))))
            (Tree.witness (12 / 7) false))))
      (Tree.witness (1 / 6) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 3) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-59 / 192) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-64 / 3) false)))
          (Tree.witness (-192 / 11) false))
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.witness (-96 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 3) false)
                  (Tree.witness (-67 / 192) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (-24) false))))
              (Tree.witness (-96 / 5) false)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.witness (-24) false)
            (Tree.witness (5 / 48) false))))))

private theorem cover5RLRRRLLLRRRR : Exterior false true false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover5RLRRRLLLRRRRTree (by decide +kernel)


private theorem cover5RLRRRLLLRRR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLLLRRRL) (hr.symm ▸ cover5RLRRRLLLRRRR)


private theorem cover5RLRRRLLLRR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLLLRRL) (hr.symm ▸ cover5RLRRRLLLRRR)


private theorem cover5RLRRRLLLR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLLLRL) (hr.symm ▸ cover5RLRRRLLLRR)


private theorem cover5RLRRRLLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLLLL) (hr.symm ▸ cover5RLRRRLLLR)

public theorem cover5RLRRRLLL_checked : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := cover5RLRRRLLL

end CFM.Six.PhaseCover
