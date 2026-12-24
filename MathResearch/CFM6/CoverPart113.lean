module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover4RRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 9) false)
          (Tree.witness (16 / 9) false))
        (Tree.split
          (Tree.witness (13 / 32) false)
          (Tree.split
            (Tree.witness (83 / 192) false)
            (Tree.witness (85 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 39) false)
          (Tree.witness (-185 / 192) true))
        (Tree.split
          (Tree.witness (35 / 96) false)
          (Tree.split
            (Tree.witness (3 / 8) false)
            (Tree.split
              (Tree.witness (-77 / 96) true)
              (Tree.witness (192 / 125) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 107) false)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 113) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 107) false)
                  (Tree.witness (77 / 192) false))
                (Tree.witness (13 / 32) false))
              (Tree.witness (64 / 39) false)))
          (Tree.split
            (Tree.witness (192 / 113) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 107) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (41 / 96) false)
                      (Tree.witness (41 / 96) false))
                    (Tree.split
                      (Tree.witness (48 / 29) false)
                      (Tree.split
                        (Tree.witness (5 / 12) false)
                        (Tree.witness (96 / 59) false)))))
                (Tree.witness (192 / 115) false))
              (Tree.witness (96 / 59) false)))))
      (Tree.witness (192 / 121) false)))

private theorem cover4RRLRLLL : Exterior false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover4RRLRLLLTree (by decide +kernel)

private def cover4RRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (192 / 113) false))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))
      (Tree.witness (83 / 192) false))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (35 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (37 / 96) false)
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true)))))

private theorem cover4RRLRLLRL : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover4RRLRLLRLTree (by decide +kernel)

private def cover4RRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (192 / 109) false)
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (192 / 115) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (85 / 192) false)
            (Tree.witness (192 / 127) false))
          (Tree.split
            (Tree.witness (27 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 61) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 65) false)
                    (Tree.witness (41 / 96) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 12) false)
                      (Tree.witness (96 / 65) false))
                    (Tree.split
                      (Tree.witness (13 / 32) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.witness (27 / 64) false))))))
              (Tree.witness (64 / 41) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 119) false)
                (Tree.split
                  (Tree.witness (27 / 64) false)
                  (Tree.witness (-64 / 55) true)))
              (Tree.witness (48 / 31) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 121) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.witness (8 / 5) false))
                      (Tree.witness (192 / 125) false)))
                  (Tree.split
                    (Tree.witness (192 / 121) false)
                    (Tree.witness (-50000000 / 38852541) true))))
              (Tree.witness (192 / 119) false)))
          (Tree.split
            (Tree.witness (-192 / 163) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 59) false)
                    (Tree.witness (-8 / 7) true))
                  (Tree.witness (-192 / 175) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) true)
                        (Tree.witness (64 / 41) false)))
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-50000000 / 38852541) true)))
              (Tree.witness (192 / 125) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 49) true)
        (Tree.witness (96 / 61) false))
      (Tree.witness (96 / 65) false)))

private theorem cover4RRLRLLRR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover4RRLRLLRRTree (by decide +kernel)


private theorem cover4RRLRLLR : Exterior false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRLRLLRL) (hr.symm ▸ cover4RRLRLLRR)


private theorem cover4RRLRLL : Exterior false true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRLRLLL) (hr.symm ▸ cover4RRLRLLR)

private def cover4RRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 53) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 13) false)
                (Tree.witness (79 / 192) false))
              (Tree.witness (5 / 12) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 101) false)
                (Tree.split
                  (Tree.witness (79 / 192) false)
                  (Tree.split
                    (Tree.witness (192 / 107) false)
                    (Tree.split
                      (Tree.witness (41 / 96) false)
                      (Tree.witness (16 / 9) false)))))
              (Tree.witness (192 / 113) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (27 / 64) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (37 / 96) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 191) true)
                (Tree.split
                  (Tree.witness (41 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 16) false)
                      (Tree.witness (-192 / 169) true))
                    (Tree.witness (-96 / 91) true))))
              (Tree.witness (96 / 61) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 33) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (27 / 64) false)
                    (Tree.split
                      (Tree.witness (7 / 16) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 181) true)
                          (Tree.split
                            (Tree.witness (13 / 32) false)
                            (Tree.witness (96 / 55) false)))
                        (Tree.witness (13 / 32) false))))
                  (Tree.split
                    (Tree.witness (24 / 13) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 185) true)
                          (Tree.witness (-31 / 192) false))
                        (Tree.witness (16 / 9) false))
                      (Tree.witness (96 / 53) false)))))
              (Tree.witness (32 / 19) false))
            (Tree.witness (192 / 109) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 175) true)
              (Tree.witness (-32 / 31) true))
            (Tree.split
              (Tree.witness (-12 / 11) true)
              (Tree.witness (-96 / 89) true))))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 125) false)
              (Tree.witness (-23 / 24) true))
            (Tree.witness (8 / 5) false))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (48 / 31) false)))
        (Tree.witness (64 / 43) false))))

private theorem cover4RRLRLRLL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover4RRLRLRLLTree (by decide +kernel)

private def cover4RRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 35) false)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 35) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 19) false)
                    (Tree.witness (-48 / 41) true))
                  (Tree.witness (-16 / 13) true)))
              (Tree.witness (32 / 19) false))
            (Tree.witness (64 / 39) false)))
        (Tree.witness (192 / 113) false)))
    (Tree.witness (192 / 119) false))

private theorem cover4RRLRLRLR : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover4RRLRLRLRTree (by decide +kernel)


private theorem cover4RRLRLRL : Exterior false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover4RRLRLRLL) (hr.symm ▸ cover4RRLRLRLR)

private def cover4RRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 91) true)
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 113) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 169) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 57) true)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (96 / 59) false)))
            (Tree.witness (-96 / 83) true))
          (Tree.witness (-64 / 55) true)))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.witness (64 / 43) false))))

private theorem cover4RRLRLRR : Exterior false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover4RRLRLRRTree (by decide +kernel)


private theorem cover4RRLRLR : Exterior false true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover4RRLRLRL) (hr.symm ▸ cover4RRLRLRR)


private theorem cover4RRLRL : Exterior false true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover4RRLRLL) (hr.symm ▸ cover4RRLRLR)

public theorem cover4RRLRL_checked : Exterior false true true (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover4RRLRL
private def cover5LLRRRRRLLLRLRRLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 17) true)
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (16 / 3) true))))
          (Tree.witness (96 / 17) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (16 / 3) true)))
      (Tree.witness (192 / 37) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (16 / 3) true))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (16 / 3) true)))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRLLLRLRRLLLRRRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRRRRRL
private def cover5LLRRRRRLRLRLRLLLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-192 / 77) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (-23 / 96) true)
                  (Tree.witness (1 / 6) false)))
              (Tree.witness (31 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 19) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 37) true)
                        (Tree.split
                          (Tree.witness (1 / 6) false)
                          (Tree.witness (-49 / 192) true)))
                      (Tree.witness (-48 / 19) true)))
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (31 / 192) false)
                          (Tree.witness (-49 / 192) true))
                        (Tree.witness (31 / 192) false))
                      (Tree.witness (-64 / 25) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-15 / 64) true)
                      (Tree.witness (-50000000 / 18699419) true)))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (31 / 192) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 19) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-48 / 19) true)
                  (Tree.witness (31 / 192) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-49 / 192) true)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-64 / 25) true))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (15679283 / 100000000) false))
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
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRLL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRLL
private def cover5LLRRRRRLRLRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (192 / 35) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-31 / 48) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRLRLRLRLLLRRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 37) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLRRLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (192 / 37) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (64 / 13) true)))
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
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLLLRRLRLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (31 / 192) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRLRLRLRLLLRRLRLLRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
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
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 25) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLRLRLRLLLRRLRLLRRRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLRRLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRLRLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 13) true)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLRRLRLLRRRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLRRLRLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRLRLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (64 / 13) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))))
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
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))))))

private theorem cover5LLRRRRRLRLRLRLLLRRLRLLRRRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLRRLRLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLRRLRLLRRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLRRRRLR)

private def cover5LLRRRRRLRLRLRLLLRRLRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLLLRRLRLLRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLRRLRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLRRLRLLRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-11 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-11 / 32), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLRRLRLLRRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLRRLRLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLRRR)


private theorem cover5LLRRRRRLRLRLRLLLRRLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLRRLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLLR)

private def cover5LLRRRRRLRLRLRLLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 19) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLRLRLRLLLRRLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLRRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRLR)

private def cover5LLRRRRRLRLRLRLLLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLRRLRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 13) true)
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
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (24 / 5) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (24 / 5) true)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (15679283 / 100000000) false)))))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLRRLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLRRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRRLR)

private def cover5LLRRRRRLRLRLRLLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 19) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLRLRLRLLLRRLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLRRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRLR)

private def cover5LLRRRRRLRLRLRLLLRRRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLRRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLRRRRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLRRRRLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 8), (3 / 16)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (31 / 192) false))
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
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false)))))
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
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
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
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRLRLRLRLLLRRRRLLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (3 / 16), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLRRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLRRRRLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRRRLLRLR)

private def cover5LLRRRRRLRLRLRLLLRRRRLLRRTree : Tree :=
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
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLRLRLRLLLRRRRLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (11 / 16), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (11 / 16), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLRRRRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (11 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (11 / 16), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRRRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLRRRRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRRRLLR)

private def cover5LLRRRRRLRLRLRLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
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
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRLRLRLRLLLRRRRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLRRRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRRRLR)

private def cover5LLRRRRRLRLRLRLLLRRRRRTree : Tree :=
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

private theorem cover5LLRRRRRLRLRLRLLLRRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLRRRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLRRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLRR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRRR)


private theorem cover5LLRRRRRLRLRLRLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLRR)

public theorem cover5LLRRRRRLRLRLRLLLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-17 / 64) true)))
        (Tree.witness (192 / 41) true))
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
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (5 / 32) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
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
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 64) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLRTree : Tree :=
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
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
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
                (Tree.witness (-60607241 / 100000000) true)))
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
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLLLTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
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
                        (Tree.witness (-39 / 64) true)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true))))))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLRTree : Tree :=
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
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true)))
              (Tree.witness (192 / 41) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRL_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRRL
private def cover5LLRRRRRRRLRLLLRLRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (32 / 7) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (9 / 64) false))
          (Tree.witness (-127 / 192) true))
        (Tree.witness (-2 / 3) true)))
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (32 / 7) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-21 / 32) true)))
              (Tree.witness (32 / 7) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 73) false)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 43) true)))
                  (Tree.witness (-96 / 73) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-192 / 145) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-125 / 192) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-96 / 73) false)))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (7 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-43 / 64) true))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-131 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.witness (13 / 96) false))
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (1 / 2), (17 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (1 / 2), (17 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-96 / 73) false))
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (32 / 7) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-125 / 192) true)))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-31 / 48) true)
                        (Tree.witness (192 / 43) true))
                      (Tree.witness (13 / 96) false)))
                  (Tree.witness (32 / 7) true))
                (Tree.witness (13 / 96) false))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (9 / 64) false)))
                  (Tree.witness (32 / 7) true))))))
        (Tree.witness (32 / 7) true)))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (192 / 43) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-96 / 73) false))))
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.witness (192 / 43) true))))
                (Tree.witness (32 / 7) true))))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (7 / 48) false))
                  (Tree.witness (-96 / 73) false))
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (13 / 96) false)))
                    (Tree.witness (13 / 96) false)))
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (9 / 64) false))))))))
      (Tree.witness (192 / 43) true))
    (Tree.split
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.witness (192 / 43) true))
                    (Tree.witness (9 / 64) false)))
                (Tree.witness (192 / 43) true))
              (Tree.witness (13 / 96) false)))
          (Tree.witness (13 / 96) false)))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.witness (9 / 64) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (192 / 41) true))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 43) true))
              (Tree.witness (13 / 96) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (1 / 2), (17 / 32), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (17 / 32), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRLRRLRTree : Tree :=
  (Tree.witness (32 / 7) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.witness (-31 / 48) true))))
                  (Tree.witness (9 / 64) false)))
              (Tree.witness (192 / 43) true))
            (Tree.witness (13 / 96) false))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (25 / 192) false))
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (25 / 192) false)
                    (Tree.witness (48 / 11) true))))
              (Tree.witness (32 / 7) true))))
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (25 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (-53 / 192) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 43) true))
            (Tree.witness (13 / 96) false)))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (32 / 7) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (11 / 16), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (5 / 8), (3 / 4), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRRL
private def cover7LLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 32) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 96) true)
          (Tree.split
            (Tree.witness (-9 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-7 / 48) true)))
              (Tree.witness (-11 / 96) true))))
        (Tree.split
          (Tree.witness (-29 / 192) true)
          (Tree.witness (35 / 192) false))))
    (Tree.witness (3 / 16) false))

private theorem cover7LLRLLLLL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover7LLRLLLLLTree (by decide +kernel)

private def cover7LLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1) false)
        (Tree.split
          (Tree.split
            (Tree.witness (43 / 192) false)
            (Tree.witness (191 / 192) false))
          (Tree.witness (32 / 29) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-11 / 96) true))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 27) false)
              (Tree.split
                (Tree.witness (1) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-1 / 6) true)
                      (Tree.witness (-50000000 / 18699419) true))))))
            (Tree.witness (-32 / 27) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 169) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-9 / 64) true))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-96 / 83) false)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 163) false)
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-32 / 27) false)))))
    (Tree.split
      (Tree.witness (89 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 6) true)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 8) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-11 / 64) true)))
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.witness (91 / 96) false)))
        (Tree.split
          (Tree.witness (-9 / 64) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.witness (-7 / 48) true))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover7LLRLLLLR : Exterior false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover7LLRLLLLRTree (by decide +kernel)


private theorem cover7LLRLLLL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7LLRLLLLL) (hr.symm ▸ cover7LLRLLLLR)

private def cover7LLRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 143) false)
    (Tree.split
      (Tree.witness (7 / 32) false)
      (Tree.witness (64 / 47) false)))

private theorem cover7LLRLLLRLLL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover7LLRLLLRLLLTree (by decide +kernel)

private def cover7LLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 16) false)
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.witness (-13 / 96) true)))
          (Tree.witness (-11 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 25) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (96 / 67) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 64) true)
                  (Tree.split
                    (Tree.witness (-96 / 79) false)
                    (Tree.split
                      (Tree.witness (1 / 6) false)
                      (Tree.witness (-50000000 / 18699419) true))))
                (Tree.witness (64 / 47) false))))
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 48) true)
                (Tree.witness (192 / 143) false))
              (Tree.witness (1 / 6) false)))))
      (Tree.witness (64 / 47) false))
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 32) true)
                  (Tree.split
                    (Tree.witness (-64 / 53) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 6) false)
                      (Tree.witness (192 / 139) false))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.witness (-96 / 77) false)
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.split
                        (Tree.witness (4 / 3) false)
                        (Tree.witness (15679283 / 100000000) false))))))
              (Tree.witness (17 / 96) false)))
          (Tree.witness (31 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 45) false)
            (Tree.witness (64 / 45) false))
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.split
              (Tree.witness (192 / 137) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.witness (192 / 137) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 47) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 145) false)
                      (Tree.split
                        (Tree.witness (192 / 137) false)
                        (Tree.split
                          (Tree.witness (1 / 6) false)
                          (Tree.witness (192 / 137) false))))
                    (Tree.witness (64 / 49) false)))
                (Tree.witness (24 / 17) false))))
          (Tree.witness (192 / 151) false)))))

private theorem cover7LLRLLLRLLR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover7LLRLLLRLLRTree (by decide +kernel)


private theorem cover7LLRLLLRLL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover7LLRLLLRLLL) (hr.symm ▸ cover7LLRLLLRLLR)

private def cover7LLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 169) false)
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.witness (1) false)))
      (Tree.witness (31 / 192) false)))

private theorem cover7LLRLLLRLR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover7LLRLLLRLRTree (by decide +kernel)


private theorem cover7LLRLLLRL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7LLRLLLRLL) (hr.symm ▸ cover7LLRLLLRLR)

private def cover7LLRLLLRRLLTree : Tree :=
  (Tree.witness (95 / 96) false)

private theorem cover7LLRLLLRRLL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover7LLRLLLRRLLTree (by decide +kernel)

private def cover7LLRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 161) false)
            (Tree.witness (-16 / 13) false))
          (Tree.split
            (Tree.witness (185 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (192 / 151) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 155) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (6 / 5) false)))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (11 / 12) false)
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.split
        (Tree.witness (64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.witness (59 / 64) false)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (15 / 16) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 41) false)
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.witness (96 / 83) false)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (1) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (15 / 16) false)
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (95 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (48 / 35) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (192 / 151) false)
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (64 / 49) false))))
          (Tree.witness (48 / 41) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (95 / 96) false)))))

private theorem cover7LLRLLLRRLR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover7LLRLLLRRLRTree (by decide +kernel)


private theorem cover7LLRLLLRRL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover7LLRLLLRRLL) (hr.symm ▸ cover7LLRLLLRRLR)

private def cover7LLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (11 / 12) false)
    (Tree.split
      (Tree.witness (191 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (185 / 192) false))
        (Tree.witness (15 / 16) false))))

private theorem cover7LLRLLLRRR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover7LLRLLLRRRTree (by decide +kernel)


private theorem cover7LLRLLLRR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover7LLRLLLRRL) (hr.symm ▸ cover7LLRLLLRRR)


private theorem cover7LLRLLLR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7LLRLLLRL) (hr.symm ▸ cover7LLRLLLRR)


private theorem cover7LLRLLL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7LLRLLLL) (hr.symm ▸ cover7LLRLLLR)

private def cover7LLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (3 / 16) false)
    (Tree.split
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (31 / 192) false)))
                (Tree.witness (1 / 6) false))
              (Tree.split
                (Tree.witness (-192 / 163) false)
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.witness (-64 / 55) false)
                (Tree.witness (11 / 64) false))))
          (Tree.witness (11 / 64) false)))
      (Tree.witness (3 / 16) false)))

private theorem cover7LLRLLRL : Exterior false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover7LLRLLRLTree (by decide +kernel)

private def cover7LLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (11 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (64 / 49) false))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (31 / 192) false))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (17 / 96) false))

private theorem cover7LLRLLRRL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover7LLRLLRRLTree (by decide +kernel)

private def cover7LLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 32) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (11 / 48) false)))
          (Tree.witness (191 / 192) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.witness (192 / 157) false))
                      (Tree.witness (-137 / 192) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (-47 / 64) true))))
              (Tree.split
                (Tree.witness (1) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (64 / 53) false))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (61 / 64) false))
                  (Tree.witness (-45 / 64) true))))))
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (181 / 192) false)
        (Tree.witness (37 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (187 / 192) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover7LLRLLRRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover7LLRLLRRRTree (by decide +kernel)


private theorem cover7LLRLLRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7LLRLLRRL) (hr.symm ▸ cover7LLRLLRRR)


private theorem cover7LLRLLR : Exterior false false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7LLRLLRL) (hr.symm ▸ cover7LLRLLRR)


private theorem cover7LLRLL : Exterior false false false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7LLRLLL) (hr.symm ▸ cover7LLRLLR)

public theorem cover7LLRLL_checked : Exterior false false false (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover7LLRLL

end CFM.Six.PhaseCover
