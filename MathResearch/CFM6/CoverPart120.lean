module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 15) false)
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 11) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 89) false)
                  (Tree.witness (-11 / 64) true))
                (Tree.witness (-11 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 43) false)
                  (Tree.split
                    (Tree.witness (-5 / 32) true)
                    (Tree.witness (32 / 15) false)))
                (Tree.witness (192 / 91) false))))
          (Tree.witness (32 / 17) false)))
      (Tree.split
        (Tree.witness (192 / 97) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 192) true)
              (Tree.witness (192 / 97) false))
            (Tree.witness (-11 / 64) true))
          (Tree.witness (32 / 17) false))))
    (Tree.witness (192 / 101) false))

private theorem cover5LLLRRL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover5LLLRRLTree (by decide +kernel)

private def cover5LLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 89) false)
        (Tree.split
          (Tree.witness (79 / 192) false)
          (Tree.witness (24 / 11) false)))
      (Tree.witness (7 / 16) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 96) false)
              (Tree.witness (-11 / 64) true))
            (Tree.witness (-11 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 43) false)
                  (Tree.witness (35 / 96) false))
                (Tree.witness (192 / 91) false))
              (Tree.split
                (Tree.witness (-29 / 192) true)
                (Tree.split
                  (Tree.witness (192 / 95) false)
                  (Tree.split
                    (Tree.witness (31 / 96) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (17 / 48) false)
                        (Tree.split
                          (Tree.witness (-1 / 6) true)
                          (Tree.witness (17 / 48) false)))
                      (Tree.witness (65 / 192) false))))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 192) true)
                  (Tree.witness (65 / 192) false))
                (Tree.witness (192 / 91) false))
              (Tree.witness (-11 / 64) true))))
        (Tree.witness (67 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 8) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 97) false)
                  (Tree.witness (11 / 32) false))
                (Tree.witness (17 / 48) false)))
            (Tree.witness (192 / 101) false)))
        (Tree.witness (65 / 192) false))))

private theorem cover5LLLRRRLL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover5LLLRRRLLTree (by decide +kernel)

private def cover5LLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 29) false)
            (Tree.witness (-35 / 192) true))
          (Tree.witness (-13 / 64) true))
        (Tree.split
          (Tree.witness (192 / 89) false)
          (Tree.split
            (Tree.witness (192 / 29) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (48 / 7) true)))
              (Tree.witness (-11 / 48) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 89) false)
            (Tree.split
              (Tree.witness (29 / 96) false)
              (Tree.witness (67 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 24) true)
                (Tree.split
                  (Tree.witness (-3 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 43) false)
                      (Tree.split
                        (Tree.witness (7 / 32) false)
                        (Tree.witness (-41 / 192) true)))
                    (Tree.split
                      (Tree.witness (-13 / 64) true)
                      (Tree.witness (-3 / 16) true)))))
              (Tree.witness (-49 / 192) true))
            (Tree.witness (-11 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 43) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 31) false)
                (Tree.split
                  (Tree.witness (53 / 192) false)
                  (Tree.witness (192 / 91) false)))
              (Tree.witness (192 / 91) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 11) false)
                    (Tree.split
                      (Tree.witness (192 / 91) false)
                      (Tree.split
                        (Tree.witness (19 / 96) false)
                        (Tree.witness (-43 / 192) true))))
                  (Tree.witness (192 / 29) true)))
              (Tree.witness (48 / 23) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 95) false)
                    (Tree.split
                      (Tree.witness (48 / 7) true)
                      (Tree.split
                        (Tree.witness (35 / 192) false)
                        (Tree.witness (-7 / 32) true)))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15 / 64) false)
                    (Tree.witness (41 / 192) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 91) false)
                      (Tree.witness (37 / 192) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (11 / 64) false)
                        (Tree.witness (96 / 47) false))
                      (Tree.witness (11 / 64) false)))))
              (Tree.witness (48 / 25) false))))))
    (Tree.witness (24 / 13) false))

private theorem cover5LLLRRRLRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover5LLLRRRLRLTree (by decide +kernel)

private def cover5LLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 64) true)
      (Tree.split
        (Tree.witness (-11 / 64) true)
        (Tree.split
          (Tree.witness (31 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.witness (-5 / 24) true))
            (Tree.witness (-19 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 192) true)
        (Tree.witness (24 / 13) false))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 24) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (21 / 64) false)
          (Tree.witness (-49 / 192) true)))))

private theorem cover5LLLRRRLRR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover5LLLRRRLRRTree (by decide +kernel)


private theorem cover5LLLRRRLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5LLLRRRLRL) (hr.symm ▸ cover5LLLRRRLRR)


private theorem cover5LLLRRRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LLLRRRLL) (hr.symm ▸ cover5LLLRRRLR)

private def cover5LLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 23) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-49 / 64) true)
                      (Tree.witness (-7 / 48) true))
                    (Tree.witness (-51 / 64) true))
                  (Tree.witness (-19 / 24) true))
                (Tree.witness (64 / 31) false)))
            (Tree.split
              (Tree.witness (24 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 15) false)
                  (Tree.split
                    (Tree.witness (-5 / 32) true)
                    (Tree.witness (96 / 47) false)))
                (Tree.witness (48 / 23) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 89) false)
              (Tree.witness (-157 / 192) true))
            (Tree.witness (2) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 32) true)
                (Tree.witness (192 / 91) false))
              (Tree.witness (-13 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 91) false)
                  (Tree.split
                    (Tree.witness (9 / 32) false)
                    (Tree.witness (-77 / 96) true)))
                (Tree.witness (192 / 91) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 4) false)
                    (Tree.witness (-155 / 192) true))
                  (Tree.witness (-13 / 16) true))
                (Tree.split
                  (Tree.witness (96 / 47) false)
                  (Tree.split
                    (Tree.witness (9 / 32) false)
                    (Tree.witness (-163 / 192) true))))))
          (Tree.split
            (Tree.witness (-5 / 6) true)
            (Tree.split
              (Tree.witness (96 / 47) false)
              (Tree.witness (-5 / 6) true)))))
      (Tree.split
        (Tree.witness (96 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 33) false)
                  (Tree.split
                    (Tree.witness (31 / 96) false)
                    (Tree.witness (-57 / 64) true)))
                (Tree.witness (35 / 96) false)))
            (Tree.witness (192 / 101) false))
          (Tree.witness (48 / 25) false)))))

private theorem cover5LLLRRRRL : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover5LLLRRRRLTree (by decide +kernel)

private def cover5LLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (6) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 89) false)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 47) false)
                      (Tree.split
                        (Tree.witness (48 / 7) true)
                        (Tree.witness (35 / 192) false)))
                    (Tree.witness (48 / 7) true)))
                (Tree.witness (96 / 47) false))))
          (Tree.witness (48 / 7) true)))
      (Tree.witness (192 / 97) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 31) false)
              (Tree.split
                (Tree.witness (-5 / 32) true)
                (Tree.witness (96 / 47) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 5) true)
                  (Tree.split
                    (Tree.witness (-11 / 64) true)
                    (Tree.witness (48 / 7) true)))
                (Tree.witness (192 / 37) true))
              (Tree.witness (-35 / 192) true)))
          (Tree.witness (16 / 9) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 49) false)
                  (Tree.split
                    (Tree.witness (7 / 32) false)
                    (Tree.witness (64 / 33) false)))
                (Tree.witness (64 / 31) false))
              (Tree.split
                (Tree.witness (7 / 32) false)
                (Tree.witness (192 / 101) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (41 / 192) false)
                    (Tree.witness (192 / 31) true))
                  (Tree.witness (37 / 192) false))
                (Tree.witness (192 / 101) false))
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.split
                  (Tree.witness (-19 / 96) true)
                  (Tree.witness (41 / 192) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-155 / 192) true)
                      (Tree.split
                        (Tree.witness (48 / 7) true)
                        (Tree.witness (-25 / 32) true)))
                    (Tree.witness (-13 / 16) true))
                  (Tree.witness (-13 / 16) true))
                (Tree.witness (192 / 97) false)))
            (Tree.split
              (Tree.witness (6) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 96) false)
                    (Tree.witness (64 / 9) true))
                  (Tree.witness (19 / 96) false))
                (Tree.witness (192 / 103) false))))))
      (Tree.witness (24 / 13) false)))

private theorem cover5LLLRRRRR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover5LLLRRRRRTree (by decide +kernel)


private theorem cover5LLLRRRR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LLLRRRRL) (hr.symm ▸ cover5LLLRRRRR)


private theorem cover5LLLRRR : Exterior false true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5LLLRRRL) (hr.symm ▸ cover5LLLRRRR)


private theorem cover5LLLRR : Exterior false true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5LLLRRL) (hr.symm ▸ cover5LLLRRR)

public theorem cover5LLLRR_checked : Exterior false true false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover5LLLRR
private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-64 / 25) true))
              (Tree.witness (192 / 37) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 37) true)
          (Tree.split
            (Tree.witness (-49 / 192) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (96 / 19) true))))
        (Tree.witness (-96 / 37) true)))
    (Tree.split
      (Tree.witness (96 / 19) true)
      (Tree.split
        (Tree.witness (96 / 19) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-64 / 25) true))
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-96 / 37) true))
              (Tree.witness (96 / 19) true)))
          (Tree.witness (64 / 13) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (31 / 192) false)))
          (Tree.witness (96 / 19) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (29 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (29 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (64 / 13) true)))
            (Tree.witness (-64 / 25) true)))
        (Tree.split
          (Tree.witness (-96 / 37) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (96 / 19) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (-96 / 37) true)))))
              (Tree.witness (31 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-49 / 192) true)
            (Tree.witness (-96 / 37) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (-96 / 37) true)
                    (Tree.witness (96 / 19) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.witness (-96 / 37) true))))
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-64 / 25) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-49 / 192) true)
            (Tree.witness (-96 / 37) true)))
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
                (Tree.witness (31 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (31 / 192) false)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (29 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (29 / 64), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 37) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (31 / 192) false))
                  (Tree.witness (96 / 19) true))))
            (Tree.witness (96 / 19) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (96 / 19) true))
                (Tree.witness (31 / 192) false)))
            (Tree.witness (96 / 19) true)))
        (Tree.witness (96 / 19) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (31 / 192) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (64 / 13) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (96 / 19) true))
                (Tree.witness (31 / 192) false)))
            (Tree.witness (96 / 19) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (31 / 192) false))
      (Tree.witness (-96 / 37) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (-24 / 19) false))))
            (Tree.witness (1 / 6) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-192 / 73) true))
              (Tree.witness (64 / 13) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (64 / 13) true)))))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (64 / 13) true))
                  (Tree.witness (15679283 / 100000000) false)))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true)))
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
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-49 / 192) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRRTree : Tree :=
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
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-49 / 192) true)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 19) false)
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-64 / 51) false))))
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 51) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (-96 / 77) false)
                    (Tree.witness (64 / 13) true)))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-50000000 / 18699419) true))))))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRLTree : Tree :=
  (Tree.witness (-96 / 37) true)

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 37) true)
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-64 / 51) false)
                (Tree.witness (-19 / 32) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (96 / 19) true))
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.witness (64 / 13) true))))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.witness (-96 / 37) true)))
                (Tree.witness (31 / 192) false))))
          (Tree.witness (-64 / 25) true))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (64 / 13) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (64 / 13) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.witness (96 / 19) true))
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.witness (64 / 13) true)))
              (Tree.witness (64 / 13) true)))
          (Tree.witness (-96 / 37) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (64 / 13) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (7 / 32)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 37) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 19) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (64 / 13) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.witness (64 / 13) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-96 / 37) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-64 / 25) true))
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (13 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (13 / 64)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 37) true)
    (Tree.split
      (Tree.witness (64 / 13) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (64 / 13) true)))
          (Tree.witness (64 / 13) true))
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (64 / 13) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRRL : Exterior false true false (⟨(-13 / 64), (-25 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-25 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-96 / 37) true)))
            (Tree.witness (31 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (64 / 13) true))
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (64 / 13) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-96 / 37) true)))
            (Tree.witness (31 / 192) false))))
      (Tree.witness (-96 / 37) true))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 13) true)
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (64 / 13) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (64 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-115 / 192) true))
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (-96 / 37) true))
              (Tree.witness (64 / 13) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-96 / 37) true)))
            (Tree.witness (31 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (64 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (-96 / 37) true))
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (64 / 13) true))))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-25 / 128), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) 0 = (⟨(-25 / 128), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (13 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (13 / 64), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (33 / 64), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (33 / 64), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 37) true)
      (Tree.split
        (Tree.witness (-96 / 37) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (64 / 13) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.split
                    (Tree.witness (-96 / 37) true)
                    (Tree.witness (-115 / 192) true)))))
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.witness (-192 / 73) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (31 / 64), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (31 / 64), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.witness (-192 / 73) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-192 / 73) true))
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
                            (Tree.witness (-96 / 37) true))
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (-50000000 / 18699419) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 73) true)
                      (Tree.witness (64 / 13) true))
                    (Tree.witness (-192 / 73) true))
                  (Tree.witness (-50000000 / 18699419) true))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 19) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.split
                      (Tree.witness (-192 / 73) true)
                      (Tree.witness (64 / 13) true)))
                  (Tree.witness (-50000000 / 18699419) true)))))
          (Tree.witness (-192 / 73) true))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-64 / 51) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-96 / 37) true)
                          (Tree.witness (64 / 13) true))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (64 / 13) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 73) true)
                          (Tree.witness (25000000 / 5300587) true))
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-192 / 73) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-96 / 37) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (64 / 13) true)
                              (Tree.witness (15679283 / 100000000) false))
                            (Tree.witness (-96 / 37) true)))
                        (Tree.witness (31 / 192) false)))
                    (Tree.witness (15679283 / 100000000) false))))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-96 / 37) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRRLTree : Tree :=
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
                (Tree.witness (-49 / 192) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRRL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 73) true)
                        (Tree.witness (64 / 13) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (24 / 5) true)
                            (Tree.witness (31 / 192) false))
                          (Tree.witness (-50000000 / 18699419) true))
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.witness (64 / 13) true)
                            (Tree.split
                              (Tree.witness (31 / 192) false)
                              (Tree.witness (64 / 13) true))))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (24 / 5) true)
                          (Tree.witness (-192 / 73) true)))
                      (Tree.witness (31 / 192) false))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 73) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-50000000 / 18699419) true))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRRLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRRL_checked : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRLRRLRRL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-9 / 32) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-53 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-39 / 64) true)))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-9 / 32) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (39 / 64), (79 / 128), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (39 / 64), (79 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-119 / 192) true))))
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true)))
          (Tree.witness (-119 / 192) true))
        (Tree.witness (-119 / 192) true)))
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (79 / 128), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (79 / 128), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (39 / 64), (79 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (79 / 128), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-55 / 192) true))
              (Tree.witness (-64 / 49) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-119 / 192) true)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-9 / 32) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (71 / 128), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (71 / 128), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (71 / 128), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (71 / 128), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-53 / 192) true))))
            (Tree.witness (32 / 7) true)))))
    (Tree.split
      (Tree.witness (-59 / 96) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-9 / 32) true)))))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRRRR
private def cover5LLRRRRRRRLRLLRRRRRRLTree : Tree :=
  (Tree.witness (11 / 96) false)

private theorem cover5LLRRRRRRRLRLLRRRRRRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 96) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (11 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.witness (7 / 64) false))
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-21 / 64) true))
                (Tree.witness (-3) true))))))
      (Tree.split
        (Tree.witness (7 / 64) false)
        (Tree.witness (-19 / 64) true))))

private theorem cover5LLRRRRRRRLRLLRRRRRRRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (23 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (11 / 96) false)
                          (Tree.witness (-29 / 96) true))
                        (Tree.witness (11 / 96) false))))
                  (Tree.witness (7 / 64) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-48 / 35) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 8) false)
                          (Tree.witness (-7 / 24) true))
                        (Tree.witness (1 / 8) false))
                      (Tree.witness (-48 / 35) false)))
                  (Tree.witness (23 / 192) false))
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-29 / 96) true)))))
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.split
            (Tree.witness (7 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-133 / 192) true)
                          (Tree.witness (-61 / 192) true))
                        (Tree.witness (7 / 64) false))))
                  (Tree.witness (5 / 48) false)))
              (Tree.witness (5 / 48) false))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (7 / 64) false))))
        (Tree.witness (19 / 192) false))))

private theorem cover5LLRRRRRRRLRLLRRRRRRRLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.witness (-45 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (-61 / 192) true))
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-96 / 71) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-11 / 16) true)
                          (Tree.witness (-5 / 16) true))
                        (Tree.split
                          (Tree.witness (-131 / 192) true)
                          (Tree.witness (-5 / 16) true)))
                      (Tree.witness (-43 / 64) true)))))
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.witness (-192 / 139) false)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-192 / 139) false))))))
            (Tree.witness (-64 / 47) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (-5 / 16) true))
              (Tree.witness (7 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-43 / 64) true)))
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (7 / 64) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.witness (-65 / 96) true))
                    (Tree.witness (-131 / 192) true))
                  (Tree.witness (-11 / 16) true)))
              (Tree.witness (11 / 96) false))
            (Tree.witness (-133 / 192) true)))))
    (Tree.split
      (Tree.witness (11 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.witness (-64 / 47) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (23 / 192) false)))
              (Tree.witness (23 / 192) false))
            (Tree.witness (-64 / 47) false)))
        (Tree.witness (7 / 64) false))))

private theorem cover5LLRRRRRRRLRLLRRRRRRRLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRRRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (11 / 16), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLRRRRRRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRRRLR)

private def cover5LLRRRRRRRLRLLRRRRRRRRTree : Tree :=
  (Tree.witness (7 / 64) false)

private theorem cover5LLRRRRRRRLRLLRRRRRRRR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLRRRRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRRRR)

public theorem cover5LLRRRRRRRLRLLRRRRRR_checked : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRRRRR
private def cover6RRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-192 / 187) true)
            (Tree.witness (-59 / 192) true)))
        (Tree.split
          (Tree.witness (1 / 24) false)
          (Tree.witness (-192 / 191) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 48) true)
                    (Tree.witness (48 / 35) false))
                  (Tree.split
                    (Tree.witness (-3 / 8) true)
                    (Tree.split
                      (Tree.witness (-64 / 59) true)
                      (Tree.witness (-35 / 96) true)))))
              (Tree.witness (-37 / 96) true))
            (Tree.witness (-37 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.witness (192 / 143) false))
              (Tree.witness (-192 / 167) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.witness (-35 / 96) true)
                    (Tree.witness (-48 / 47) true)))
                (Tree.witness (192 / 145) false))
              (Tree.witness (-37 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-12 / 11) true)
                      (Tree.witness (-19 / 48) true))
                    (Tree.witness (-12 / 11) true))
                  (Tree.witness (-192 / 173) true)))
              (Tree.witness (-192 / 167) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.split
                      (Tree.witness (-192 / 175) true)
                      (Tree.witness (-25 / 64) true)))))
              (Tree.witness (-19 / 48) true)))
          (Tree.split
            (Tree.witness (-192 / 181) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 95) true)
                (Tree.witness (32 / 25) false))
              (Tree.witness (-96 / 85) true))))))
    (Tree.split
      (Tree.witness (-61 / 192) true)
      (Tree.split
        (Tree.witness (-37 / 96) true)
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.witness (-19 / 48) true))))))

private theorem cover6RRRRLLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover6RRRRLLLLTree (by decide +kernel)

private def cover6RRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 48) false)
                (Tree.witness (-65 / 192) true))
              (Tree.witness (-71 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 192) false)
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (-1 / 192) false)))
              (Tree.witness (-71 / 192) true))))
        (Tree.witness (-1 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-79 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-25 / 64) true))
              (Tree.witness (-79 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-5 / 12) true))
              (Tree.witness (-41 / 96) true))))
        (Tree.split
          (Tree.witness (-73 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 192) true)
                    (Tree.witness (-96 / 95) true))
                  (Tree.witness (1 / 96) false))
                (Tree.split
                  (Tree.witness (16 / 13) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 155) false)
                      (Tree.split
                        (Tree.witness (48 / 37) false)
                        (Tree.witness (-41 / 96) true)))
                    (Tree.witness (-12 / 11) true))))
              (Tree.witness (-37 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 96) true)
                    (Tree.witness (-48 / 47) true))
                  (Tree.witness (-5 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-83 / 192) true)
                    (Tree.witness (192 / 161) false))
                  (Tree.split
                    (Tree.witness (-77 / 192) true)
                    (Tree.split
                      (Tree.witness (192 / 161) false)
                      (Tree.split
                        (Tree.witness (64 / 51) false)
                        (Tree.witness (-13 / 32) true))))))
              (Tree.witness (-19 / 48) true))))))
    (Tree.witness (-3 / 8) true))

private theorem cover6RRRRLLLR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover6RRRRLLLRTree (by decide +kernel)


private theorem cover6RRRRLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6RRRRLLLL) (hr.symm ▸ cover6RRRRLLLR)

private def cover6RRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32 / 31) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 179) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 185) true)
                (Tree.witness (64 / 49) false))
              (Tree.witness (-192 / 167) true)))
          (Tree.witness (-192 / 175) true))
        (Tree.witness (-192 / 181) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.witness (-24 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.witness (-19 / 48) true))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (-50000000 / 38852541) true))))

private theorem cover6RRRRLLRL : Exterior false false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover6RRRRLLRLTree (by decide +kernel)

private def cover6RRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 95) true)
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (-35 / 96) true)))
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true)))
              (Tree.witness (-61 / 192) true)))
          (Tree.witness (-96 / 91) true))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 79) false)
                  (Tree.witness (-192 / 187) true))
                (Tree.witness (24 / 19) false))
              (Tree.witness (-37 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (63 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-24 / 23) true)
                      (Tree.split
                        (Tree.witness (192 / 161) false)
                        (Tree.witness (-73 / 192) true)))
                    (Tree.witness (-64 / 63) true)))
                (Tree.witness (31 / 32) false))
              (Tree.witness (-19 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 71) true)
              (Tree.witness (-64 / 55) true))
            (Tree.split
              (Tree.witness (192 / 71) true)
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-19 / 48) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (192 / 157) false))
              (Tree.witness (-32 / 29) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (48 / 41) false))
              (Tree.witness (-192 / 167) true)))
          (Tree.witness (-64 / 59) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 64) true)
        (Tree.witness (-1 / 32) false))
      (Tree.witness (-3 / 8) true)))

private theorem cover6RRRRLLRR : Exterior false false true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover6RRRRLLRRTree (by decide +kernel)


private theorem cover6RRRRLLR : Exterior false false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6RRRRLLRL) (hr.symm ▸ cover6RRRRLLRR)


private theorem cover6RRRRLL : Exterior false false true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6RRRRLLL) (hr.symm ▸ cover6RRRRLLR)

private def cover6RRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 16) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 89) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 96) false)
                        (Tree.witness (-192 / 173) true))
                      (Tree.split
                        (Tree.witness (7 / 192) false)
                        (Tree.witness (-96 / 91) true))))
                  (Tree.witness (-1 / 96) false)))
              (Tree.witness (-16 / 15) true))
            (Tree.witness (-64 / 57) true)))
        (Tree.split
          (Tree.witness (-1 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-13 / 32) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 181) true)
                          (Tree.split
                            (Tree.witness (48 / 37) false)
                            (Tree.witness (-77 / 192) true)))
                        (Tree.witness (-32 / 31) true))
                      (Tree.witness (-64 / 61) true)))
                  (Tree.witness (-1 / 32) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (64 / 51) false)
                            (Tree.witness (-79 / 192) true))
                          (Tree.split
                            (Tree.witness (64 / 53) false)
                            (Tree.witness (-5 / 12) true)))
                        (Tree.witness (-64 / 61) true))
                      (Tree.split
                        (Tree.witness (-1 / 32) false)
                        (Tree.witness (-192 / 187) true))))
                  (Tree.witness (-13 / 192) false))))
            (Tree.split
              (Tree.witness (-1 / 48) false)
              (Tree.witness (-12 / 11) true))))
        (Tree.witness (-13 / 192) false)))
    (Tree.witness (-8 / 7) true))

private theorem cover6RRRRLR : Exterior false false true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover6RRRRLRTree (by decide +kernel)


private theorem cover6RRRRL : Exterior false false true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6RRRRLL) (hr.symm ▸ cover6RRRRLR)

private def cover6RRRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 49) false)
                  (Tree.split
                    (Tree.witness (-79 / 192) true)
                    (Tree.witness (192 / 157) false)))
                (Tree.witness (192 / 151) false))
              (Tree.witness (192 / 149) false)))
          (Tree.witness (48 / 41) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 12) true)
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (-64 / 25) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.witness (-23 / 48) true))
              (Tree.witness (-96 / 35) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 71) false)
                (Tree.witness (-91 / 192) true))
              (Tree.witness (-48 / 17) false)))))
      (Tree.split
        (Tree.witness (192 / 155) false)
        (Tree.witness (-15 / 32) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 51) false)
        (Tree.witness (-50000000 / 18699419) false))
      (Tree.witness (192 / 157) false)))

private theorem cover6RRRRRLLLLLL : Exterior false false true (⟨(0), (1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover6RRRRRLLLLLLTree (by decide +kernel)

private def cover6RRRRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.witness (-192 / 167) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (13 / 96) false))
              (Tree.witness (64 / 51) false))
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (192 / 151) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (6 / 5) false))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.witness (-192 / 157) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-192 / 71) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-47 / 96) true)))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) false)
                (Tree.split
                  (Tree.witness (192 / 163) false)
                  (Tree.witness (-96 / 35) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 51) false)
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.witness (192 / 151) false)))
          (Tree.witness (6 / 5) false))
        (Tree.split
          (Tree.witness (-85 / 192) true)
          (Tree.split
            (Tree.witness (-11 / 24) true)
            (Tree.split
              (Tree.witness (-31 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 161) false)
                  (Tree.witness (-23 / 48) true))
                (Tree.witness (-47 / 96) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 79) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.witness (-192 / 71) false)
            (Tree.witness (-50000000 / 38852541) true))))
      (Tree.split
        (Tree.witness (64 / 51) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (192 / 163) false)))))

private theorem cover6RRRRRLLLLLR : Exterior false false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover6RRRRRLLLLLRTree (by decide +kernel)


private theorem cover6RRRRRLLLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover6RRRRRLLLLLL) (hr.symm ▸ cover6RRRRRLLLLLR)

private def cover6RRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (32 / 29) false))
                (Tree.witness (192 / 173) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-96 / 35) false)
                  (Tree.witness (192 / 173) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (96 / 91) false))
      (Tree.witness (192 / 181) false))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (48 / 43) false))
              (Tree.witness (17 / 192) false))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 173) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 65) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 17) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-32 / 11) false)))
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (1) false))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (32 / 29) false))))

private theorem cover6RRRRRLLLLR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover6RRRRRLLLLRTree (by decide +kernel)


private theorem cover6RRRRRLLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover6RRRRRLLLLL) (hr.symm ▸ cover6RRRRRLLLLR)

private def cover6RRRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 24) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) false)
        (Tree.witness (-89 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 48) true)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (-50000000 / 38852541) true))))
          (Tree.witness (-15 / 32) true))
        (Tree.witness (-23 / 48) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (-96 / 71) true)))
          (Tree.witness (-91 / 192) true)))))

private theorem cover6RRRRRLLLRL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover6RRRRRLLLRLTree (by decide +kernel)

private def cover6RRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 31) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (-192 / 65) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 65) false))))
          (Tree.witness (-64 / 21) false))
        (Tree.witness (-1 / 2) true))
      (Tree.split
        (Tree.witness (-48 / 17) false)
        (Tree.split
          (Tree.witness (1) false)
          (Tree.witness (-96 / 31) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 17) false)
                  (Tree.witness (-97 / 192) true))
                (Tree.witness (-48 / 17) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 65) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-192 / 59) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (5 / 48) false))
          (Tree.witness (-35 / 64) true)))
      (Tree.split
        (Tree.witness (-192 / 65) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 11) false)
                  (Tree.witness (-17 / 32) true))
                (Tree.witness (1) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-3) false)
                  (Tree.witness (-33 / 64) true))
                (Tree.witness (-192 / 61) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 31) false)
                  (Tree.witness (181 / 192) false))
                (Tree.witness (181 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 5) false)
                  (Tree.witness (95 / 96) false))
                (Tree.witness (95 / 96) false))))
          (Tree.witness (-192 / 59) false)))))

private theorem cover6RRRRRLLLRR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover6RRRRRLLLRRTree (by decide +kernel)


private theorem cover6RRRRRLLLR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover6RRRRRLLLRL) (hr.symm ▸ cover6RRRRRLLLRR)


private theorem cover6RRRRRLLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover6RRRRRLLLL) (hr.symm ▸ cover6RRRRRLLLR)

private def cover6RRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 64) true)
          (Tree.witness (48 / 41) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (-1 / 2) true))
              (Tree.witness (-31 / 64) true))
            (Tree.witness (-1 / 2) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 155) false)
              (Tree.split
                (Tree.witness (-7 / 16) true)
                (Tree.witness (192 / 163) false)))
            (Tree.split
              (Tree.witness (96 / 79) false)
              (Tree.witness (-91 / 192) true)))))
      (Tree.split
        (Tree.witness (185 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 48) false)
              (Tree.witness (-13 / 24) true))
            (Tree.witness (-37 / 64) true))
          (Tree.witness (181 / 192) false))))
    (Tree.split
      (Tree.witness (-23 / 48) true)
      (Tree.split
        (Tree.witness (-25 / 48) true)
        (Tree.split
          (Tree.witness (-9 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1) false)
              (Tree.witness (-107 / 192) true))
            (Tree.witness (-109 / 192) true))))))

private theorem cover6RRRRRLLR : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover6RRRRRLLRTree (by decide +kernel)


private theorem cover6RRRRRLL : Exterior false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6RRRRRLLL) (hr.symm ▸ cover6RRRRRLLR)

private def cover6RRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 51) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (16 / 13) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 155) false)
                (Tree.witness (-50000000 / 18699419) false))
              (Tree.witness (1) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 13) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (6 / 5) false))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (192 / 155) false)
                (Tree.witness (-50000000 / 38852541) true)))))
        (Tree.witness (96 / 91) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 23) false)
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (-192 / 61) false)))
    (Tree.split
      (Tree.witness (192 / 169) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (191 / 192) false)
                (Tree.witness (-91 / 192) true))
              (Tree.witness (-15 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (1) false))
                (Tree.witness (-23 / 48) true))
              (Tree.witness (-91 / 192) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (175 / 192) false))
                (Tree.witness (-23 / 48) true)))))
        (Tree.witness (47 / 48) false))))

private theorem cover6RRRRRLR : Exterior false false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover6RRRRRLRTree (by decide +kernel)


private theorem cover6RRRRRL : Exterior false false true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6RRRRRLL) (hr.symm ▸ cover6RRRRRLR)

private def cover6RRRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-32 / 27) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (192 / 151) false))
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (192 / 151) false)))
            (Tree.witness (192 / 163) false))
          (Tree.split
            (Tree.witness (1 / 12) false)
            (Tree.witness (17 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 53) false)
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.split
          (Tree.witness (64 / 51) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.witness (96 / 83) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (96 / 79) false)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) true))))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (32 / 25) false))
              (Tree.witness (96 / 77) false))
            (Tree.witness (32 / 27) false))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.split
                (Tree.witness (5 / 96) false)
                (Tree.witness (-50000000 / 38852541) true))))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) true)
        (Tree.split
          (Tree.witness (64 / 51) false)
          (Tree.witness (-50000000 / 38852541) true)))))

private theorem cover6RRRRRRLLLL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover6RRRRRRLLLLTree (by decide +kernel)

private def cover6RRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 8) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 169) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) true)))))
        (Tree.witness (192 / 179) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-96 / 73) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (5 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 169) false)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.witness (192 / 181) false))))

private theorem cover6RRRRRRLLLR : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover6RRRRRRLLLRTree (by decide +kernel)


private theorem cover6RRRRRRLLL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover6RRRRRRLLLL) (hr.symm ▸ cover6RRRRRRLLLR)

private def cover6RRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.witness (-48 / 35) true)))
            (Tree.witness (-31 / 64) true)))
        (Tree.witness (-50000000 / 38852541) true))
      (Tree.witness (-50000000 / 38852541) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-64 / 49) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-4 / 3) true)
              (Tree.split
                (Tree.witness (-192 / 55) false)
                (Tree.witness (-48 / 35) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 96) false)
                      (Tree.witness (-49 / 96) true))
                    (Tree.witness (-101 / 192) true)))
                (Tree.split
                  (Tree.witness (7 / 192) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) true)
                    (Tree.witness (7 / 192) false))))
              (Tree.witness (11 / 192) false))
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.split
                    (Tree.witness (-48 / 35) true)
                    (Tree.witness (-53 / 96) true)))))))
        (Tree.split
          (Tree.witness (-192 / 145) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.split
                      (Tree.witness (192 / 175) false)
                      (Tree.witness (-101 / 192) true)))
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-64 / 49) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 96) false)
                    (Tree.witness (17 / 192) false))
                  (Tree.split
                    (Tree.witness (-96 / 73) true)
                    (Tree.witness (23 / 24) false)))
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-192 / 145) true))))
            (Tree.split
              (Tree.witness (-4 / 3) true)
              (Tree.split
                (Tree.witness (-24 / 7) false)
                (Tree.witness (-48 / 35) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 35) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 96) false)
                (Tree.witness (-192 / 139) true))
              (Tree.witness (3 / 64) false))
            (Tree.witness (-96 / 65) true)))
        (Tree.witness (-48 / 35) true))))

private theorem cover6RRRRRRLLR : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover6RRRRRRLLRTree (by decide +kernel)


private theorem cover6RRRRRRLL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover6RRRRRRLLL) (hr.symm ▸ cover6RRRRRRLLR)

private def cover6RRRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.witness (192 / 155) false))
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.witness (192 / 155) false)))
            (Tree.witness (32 / 27) false))
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.witness (11 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.witness (48 / 41) false)))
            (Tree.witness (-33 / 64) true))
          (Tree.witness (-47 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 13) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (48 / 41) false)))
        (Tree.split
          (Tree.witness (64 / 53) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.witness (-32 / 27) true)))
            (Tree.witness (8 / 7) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 64) false)
                (Tree.witness (96 / 77) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 96) false)
                  (Tree.split
                    (Tree.witness (24 / 19) false)
                    (Tree.witness (-1 / 64) false)))
                (Tree.witness (64 / 51) false)))
            (Tree.witness (32 / 27) false))
          (Tree.witness (1 / 24) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (48 / 41) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 77) false)
                    (Tree.witness (-29 / 64) true))
                  (Tree.split
                    (Tree.witness (64 / 53) false)
                    (Tree.witness (-15 / 32) true)))
                (Tree.witness (32 / 27) false)))
            (Tree.witness (96 / 83) false))
          (Tree.witness (1 / 32) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 155) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) true)
            (Tree.witness (48 / 41) false)))
        (Tree.split
          (Tree.witness (96 / 79) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 96) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-50000000 / 38852541) true))
            (Tree.witness (8 / 7) false))))))

private theorem cover6RRRRRRLRLL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover6RRRRRRLRLLTree (by decide +kernel)

private def cover6RRRRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.witness (11 / 192) false))
        (Tree.witness (-35 / 64) true))
      (Tree.witness (31 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 57) false)
          (Tree.witness (3 / 64) false))
        (Tree.split
          (Tree.witness (63 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.split
                (Tree.witness (-35 / 64) true)
                (Tree.witness (95 / 96) false)))
            (Tree.witness (1 / 24) false))))
      (Tree.witness (47 / 48) false)))

private theorem cover6RRRRRRLRLR : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover6RRRRRRLRLRTree (by decide +kernel)


private theorem cover6RRRRRRLRL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover6RRRRRRLRLL) (hr.symm ▸ cover6RRRRRRLRLR)

private def cover6RRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.witness (-192 / 145) true)))
            (Tree.witness (-47 / 96) true))
          (Tree.witness (-31 / 64) true)))
      (Tree.split
        (Tree.witness (-15 / 32) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (-95 / 192) true)
                (Tree.witness (-7 / 192) false)))
            (Tree.witness (-47 / 96) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (187 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 96) false)
                      (Tree.witness (-103 / 192) true))
                    (Tree.witness (-13 / 24) true))
                  (Tree.witness (191 / 192) false)))
              (Tree.witness (1) false))
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (-16 / 11) true)))))
          (Tree.witness (-13 / 24) true)))
      (Tree.split
        (Tree.witness (1 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.witness (-64 / 49) true))
                (Tree.witness (-64 / 47) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 192) false)
                  (Tree.witness (91 / 96) false))
                (Tree.split
                  (Tree.witness (7 / 192) false)
                  (Tree.witness (61 / 64) false))))
            (Tree.split
              (Tree.witness (-96 / 71) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (-48 / 35) true))
                (Tree.witness (-24 / 17) true))))
          (Tree.split
            (Tree.witness (24 / 23) false)
            (Tree.witness (-13 / 24) true))))))

private theorem cover6RRRRRRLRR : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover6RRRRRRLRRTree (by decide +kernel)


private theorem cover6RRRRRRLR : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover6RRRRRRLRL) (hr.symm ▸ cover6RRRRRRLRR)


private theorem cover6RRRRRRL : Exterior false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover6RRRRRRLL) (hr.symm ▸ cover6RRRRRRLR)

private def cover6RRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.witness (64 / 51) false)
                (Tree.witness (-50000000 / 38852541) true)))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 7) false)
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (187 / 192) false))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (181 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (47 / 48) false))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (61 / 64) false)))))
      (Tree.witness (-64 / 49) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 43) false)
          (Tree.witness (192 / 173) false))
        (Tree.witness (179 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) true)
                  (Tree.witness (1) false))
                (Tree.witness (-23 / 48) true)))
            (Tree.witness (-50000000 / 38852541) true))
          (Tree.witness (-50000000 / 38852541) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 24) false)
                (Tree.witness (-96 / 67) true))
              (Tree.witness (187 / 192) false))
            (Tree.witness (187 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) true)
              (Tree.witness (191 / 192) false))
            (Tree.witness (191 / 192) false))))))

private theorem cover6RRRRRRR : Exterior false false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover6RRRRRRRTree (by decide +kernel)


private theorem cover6RRRRRR : Exterior false false true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover6RRRRRRL) (hr.symm ▸ cover6RRRRRRR)


private theorem cover6RRRRR : Exterior false false true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover6RRRRRL) (hr.symm ▸ cover6RRRRRR)


private theorem cover6RRRR : Exterior false false true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6RRRRL) (hr.symm ▸ cover6RRRRR)

public theorem cover6RRRR_checked : Exterior false false true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover6RRRR

end CFM.Six.PhaseCover
