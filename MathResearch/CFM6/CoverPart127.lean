module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 59) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-107 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 11) true)
                  (Tree.split
                    (Tree.witness (64 / 7) true)
                    (Tree.split
                      (Tree.witness (48 / 5) true)
                      (Tree.witness (-192 / 167) false))))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 5) true)
                      (Tree.witness (-32 / 29) false))
                    (Tree.witness (-64 / 59) false))
                  (Tree.witness (192 / 25) true))))
            (Tree.split
              (Tree.witness (-32 / 29) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 57) false)
                  (Tree.split
                    (Tree.witness (192 / 109) false)
                    (Tree.witness (-192 / 169) false)))
                (Tree.split
                  (Tree.witness (-48 / 43) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 13) true)
                      (Tree.witness (-192 / 163) false))
                    (Tree.witness (-96 / 85) false))))))
          (Tree.witness (-8 / 7) false)))
      (Tree.split
        (Tree.witness (-32 / 29) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 5) true)
                      (Tree.witness (-48 / 43) false))
                    (Tree.witness (-53 / 96) true))
                  (Tree.witness (96 / 11) true))
                (Tree.witness (-35 / 64) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 57) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (8) true)
                      (Tree.witness (-48 / 41) false))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-192 / 169) false)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-113 / 192) true)))))

private theorem cover5LLRRLLRRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover5LLRRLLRRLTree (by decide +kernel)

private def cover5LLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 31) false)
            (Tree.witness (32 / 25) false))
          (Tree.witness (-192 / 185) false))
        (Tree.witness (24 / 19) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (96 / 83) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 55) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 83) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 83) false)
                  (Tree.witness (48 / 31) false))
                (Tree.witness (-96 / 79) false)))
            (Tree.split
              (Tree.witness (64 / 47) false)
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (16 / 11) false)))))
          (Tree.witness (-192 / 163) false)))
      (Tree.split
        (Tree.witness (-64 / 55) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-96 / 79) false))
            (Tree.split
              (Tree.witness (8 / 7) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (192 / 139) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (64 / 49) false)
                    (Tree.witness (-50000000 / 38852541) false))))))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRLLRRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover5LLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRLLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLLRRL) (hr.symm ▸ cover5LLRRLLRRR)

public theorem cover5LLRRLLRR_checked : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := cover5LLRRLLRR
private def cover5LLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 103) false)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (64 / 31) false)
            (Tree.split
              (Tree.witness (2) false)
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 192) true)
              (Tree.witness (-7 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 29) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 31) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 49) false)
                  (Tree.split
                    (Tree.witness (-41 / 192) true)
                    (Tree.witness (48 / 25) false)))
                (Tree.witness (-47 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 29) true)
                    (Tree.witness (64 / 33) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-64 / 29) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-192 / 85) true))
                      (Tree.witness (-64 / 29) true))
                    (Tree.split
                      (Tree.witness (32 / 5) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 85) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-16 / 7) true)))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-12 / 5) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-49 / 192) true)))))))
      (Tree.witness (192 / 109) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.witness (-19 / 96) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 192) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (-35 / 192) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-3 / 16) true))
                (Tree.witness (-1 / 4) true))))))
      (Tree.split
        (Tree.witness (12 / 7) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover5LLRRRLLLTree (by decide +kernel)

private def cover5LLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 7) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-67 / 192) true)))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (16 / 9) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-192 / 67) true))
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.witness (-50000000 / 18699419) true))))))
    (Tree.witness (-96 / 35) true))

private theorem cover5LLRRRLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover5LLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRLLL) (hr.symm ▸ cover5LLRRRLLR)

private def cover5LLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 47) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 13) true)
                    (Tree.split
                      (Tree.witness (64 / 9) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-16 / 7) true)
                          (Tree.witness (192 / 31) true))
                        (Tree.witness (32 / 5) true))))
                  (Tree.witness (96 / 13) true)))
              (Tree.witness (64 / 31) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 53) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 35) false)
                    (Tree.witness (-32 / 13) true))
                  (Tree.split
                    (Tree.witness (48 / 7) true)
                    (Tree.split
                      (Tree.witness (192 / 29) true)
                      (Tree.split
                        (Tree.witness (-6 / 5) false)
                        (Tree.witness (6) true))))))
              (Tree.witness (64 / 33) false))))
        (Tree.witness (192 / 31) true)))
    (Tree.witness (48 / 25) false))

private theorem cover5LLRRRLRLL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover5LLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 103) false)
      (Tree.split
        (Tree.witness (12 / 7) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (192 / 115) false)))
          (Tree.witness (-48 / 17) true))))
    (Tree.witness (192 / 109) false))

private theorem cover5LLRRRLRLRLL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover5LLRRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 107) false)
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 55) false)
        (Tree.split
          (Tree.witness (-13 / 64) true)
          (Tree.witness (192 / 113) false)))
      (Tree.witness (-13 / 64) true)))

private theorem cover5LLRRRLRLRLRLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (192 / 113) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.split
                    (Tree.witness (-32 / 13) true)
                    (Tree.witness (16 / 9) false)))
                (Tree.witness (32 / 17) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (96 / 55) false))
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.split
                      (Tree.witness (192 / 109) false)
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (96 / 53) false)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (12 / 7) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (24 / 13) false))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (192 / 109) false))))))
      (Tree.witness (192 / 107) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (-37 / 192) true))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (192 / 113) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 96) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (12 / 7) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 64) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-37 / 192) true))))
                    (Tree.witness (32 / 19) false)))
                (Tree.witness (96 / 53) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 121) false)
                  (Tree.split
                    (Tree.witness (-37 / 192) true)
                    (Tree.witness (96 / 61) false)))
                (Tree.witness (-37 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (48 / 29) false))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (48 / 29) false)
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (64 / 39) false))))))))
      (Tree.witness (96 / 59) false)))

private theorem cover5LLRRRLRLRLRLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRLRLRLRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRLRLRLRLL) (hr.symm ▸ cover5LLRRRLRLRLRLR)

private def cover5LLRRRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 107) false)
    (Tree.split
      (Tree.witness (64 / 39) false)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 29) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.split
                (Tree.witness (32 / 21) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 61) false)
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (48 / 31) false)))
                  (Tree.witness (192 / 113) false))))
            (Tree.witness (8 / 5) false)))
        (Tree.witness (192 / 107) false))))

private theorem cover5LLRRRLRLRLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 2 cover5LLRRRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRLRLRLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRLRLRLRL) (hr.symm ▸ cover5LLRRRLRLRLRR)


private theorem cover5LLRRRLRLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRLRLRLL) (hr.symm ▸ cover5LLRRRLRLRLR)

private def cover5LLRRRLRLRRTree : Tree :=
  (Tree.witness (192 / 107) false)

private theorem cover5LLRRRLRLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover5LLRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRLRLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRLRLRL) (hr.symm ▸ cover5LLRRRLRLRR)


private theorem cover5LLRRRLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRLRLL) (hr.symm ▸ cover5LLRRRLRLR)

private def cover5LLRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 85) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (192 / 95) false)))
          (Tree.witness (48 / 23) false))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (192 / 103) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 97) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 97) false)
                (Tree.witness (-64 / 25) true))
              (Tree.witness (192 / 103) false)))
          (Tree.witness (96 / 47) false))
        (Tree.split
          (Tree.witness (-32 / 13) true)
          (Tree.witness (48 / 25) false)))))

private theorem cover5LLRRRLRRLLL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover5LLRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 41) true)
            (Tree.split
              (Tree.witness (192 / 97) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 29) false)
                  (Tree.witness (48 / 23) false))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 85) false)
                    (Tree.split
                      (Tree.witness (-48 / 43) false)
                      (Tree.witness (192 / 29) true)))
                  (Tree.witness (192 / 97) false))
                (Tree.witness (-64 / 27) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-7 / 16) true))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.witness (-89 / 192) true)
                (Tree.witness (-192 / 163) false)))))
        (Tree.witness (192 / 101) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (192 / 101) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.witness (192 / 103) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (64 / 35) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 167) false)
          (Tree.split
            (Tree.witness (-48 / 43) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-97 / 192) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (96 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 32) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (32 / 17) false)
              (Tree.witness (-91 / 192) true)))))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRLRRLLRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5LLRRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.witness (-32 / 27) false))
            (Tree.witness (64 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (32 / 5) true)))
        (Tree.witness (32 / 17) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (192 / 31) true))
                (Tree.witness (-64 / 55) false))
              (Tree.witness (-192 / 161) false))
            (Tree.split
              (Tree.witness (64 / 9) true)
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.witness (-96 / 79) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.witness (-32 / 27) false))
              (Tree.witness (-107 / 192) true))
            (Tree.witness (192 / 29) true)))
        (Tree.witness (32 / 17) false))
      (Tree.split
        (Tree.witness (-16 / 13) false)
        (Tree.split
          (Tree.witness (192 / 103) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (16 / 9) false))))))

private theorem cover5LLRRRLRRLLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5LLRRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRLRRLLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRLRRLLRL) (hr.symm ▸ cover5LLRRRLRRLLRR)


private theorem cover5LLRRRLRRLL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRLRRLLL) (hr.symm ▸ cover5LLRRRLRRLLR)

private def cover5LLRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 17) false)
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 13) false)
        (Tree.split
          (Tree.witness (-41 / 96) true)
          (Tree.witness (96 / 55) false)))
      (Tree.witness (24 / 13) false)))

private theorem cover5LLRRRLRRLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover5LLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRLRRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRLRRLL) (hr.symm ▸ cover5LLRRRLRRLR)

private def cover5LLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (96 / 65) false)
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 71) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-96 / 35) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (8 / 5) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (96 / 61) false)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (96 / 55) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (64 / 43) false))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (8 / 5) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-64 / 23) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (192 / 119) false))))
            (Tree.witness (-96 / 73) false)))))
    (Tree.split
      (Tree.witness (192 / 113) false)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 29) false)
          (Tree.witness (-32 / 11) true))
        (Tree.witness (192 / 115) false))))

private theorem cover5LLRRRLRRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover5LLRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRLRRL) (hr.symm ▸ cover5LLRRRLRRR)


private theorem cover5LLRRRLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRLRL) (hr.symm ▸ cover5LLRRRLRR)


private theorem cover5LLRRRL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRLL) (hr.symm ▸ cover5LLRRRLR)

public theorem cover5LLRRRL_checked : Exterior false true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover5LLRRRL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLLLTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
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
                      (Tree.witness (-50000000 / 38852541) false))))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true))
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
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLR : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 16), (-47 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRL_checked : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLLTree : Tree :=
  (Tree.split
    Tree.localLeaf
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (293 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (293 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRLTree : Tree :=
  Tree.localLeaf

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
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
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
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
                    Tree.localLeaf
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    Tree.localLeaf
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (293 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRLTree : Tree :=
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
                        Tree.localLeaf
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        Tree.localLeaf
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (293 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (293 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  Tree.localLeaf
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))))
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (293 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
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
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (293 / 512), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (293 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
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
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (293 / 512), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (293 / 512), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLRTree : Tree :=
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (263 / 512), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRRTree : Tree :=
  (Tree.split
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
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (65 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (65 / 256), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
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
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLLLTree : Tree :=
  (Tree.split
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-5 / 8) true)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (9 / 64) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-119 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-121 / 192) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-119 / 192) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (7 / 48) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-53 / 192) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true)))))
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
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-13 / 48) true))
              (Tree.witness (9 / 64) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (7 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-121 / 192) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (9 / 64) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (9 / 64) false)))
                    (Tree.witness (32 / 7) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.witness (15679283 / 100000000) false))))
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
                          (Tree.witness (-121 / 192) true)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-5 / 8) true))
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-5 / 8) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-5 / 8) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (7 / 48) false))
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-53 / 192) true))))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (32 / 7) true)
                        (Tree.witness (7 / 48) false))
                      (Tree.witness (-121 / 192) true)))
                  (Tree.witness (7 / 48) false))))))
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.witness (-61 / 96) true)))))
    (Tree.witness (7 / 48) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLRRTree : Tree :=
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
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-121 / 192) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-121 / 192) true))
        (Tree.witness (-60607241 / 100000000) true)))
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
                      (Tree.witness (7 / 48) false)
                      (Tree.witness (-5 / 8) true)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (7 / 48) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (9 / 64) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (9 / 64) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-23 / 64), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (9 / 64) false)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (17 / 32), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 7) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (32 / 7) true))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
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
                          (Tree.witness (192 / 41) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (32 / 7) true)))
                        (Tree.witness (-121 / 192) true))
                      (Tree.witness (-121 / 192) true))
                    (Tree.witness (-61 / 96) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-5 / 8) true)
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.split
                        (Tree.witness (9 / 64) false)
                        (Tree.witness (-41 / 64) true)))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (9 / 16), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLR
private def cover5RRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 5) false)
          (Tree.split
            (Tree.witness (32) true)
            (Tree.split
              (Tree.witness (96 / 5) true)
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.witness (16) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 7) true)
            (Tree.witness (-59 / 96) true))
          (Tree.witness (192 / 17) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 59) false)
          (Tree.split
            (Tree.witness (96 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-32 / 9) false)
                    (Tree.split
                      (Tree.witness (96 / 7) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-96 / 25) false))))))
              (Tree.witness (-192 / 53) false))))
        (Tree.split
          (Tree.witness (-64 / 17) false)
          (Tree.split
            (Tree.witness (64 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 5) true)
                (Tree.witness (-32 / 7) false))
              (Tree.witness (-4) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 55) false)
        (Tree.split
          (Tree.witness (-192 / 59) false)
          (Tree.split
            (Tree.witness (192 / 17) true)
            (Tree.witness (-64 / 15) false))))
      (Tree.witness (-64 / 17) false)))

private theorem cover5RRLLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover5RRLLLLTree (by decide +kernel)

private def cover5RRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32) true)
        (Tree.split
          (Tree.witness (48) true)
          (Tree.witness (-96 / 29) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 35) false)
          (Tree.split
            (Tree.witness (-157 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 5) false)
                (Tree.witness (-85 / 96) true))
              (Tree.witness (12) true))))
        (Tree.witness (192 / 71) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-192 / 49) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (8 / 3) false))
                (Tree.witness (192 / 7) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 53) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-96 / 25) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 41) false)
          (Tree.witness (-23 / 32) true))
        (Tree.split
          (Tree.witness (192 / 73) false)
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.witness (-37 / 48) true)))))))

private theorem cover5RRLLLRLL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover5RRLLLRLLTree (by decide +kernel)

private def cover5RRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 25) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 9) false)
                (Tree.split
                  (Tree.witness (192 / 67) false)
                  (Tree.witness (-64 / 19) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (192 / 13) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (96 / 37) false)))
            (Tree.split
              (Tree.witness (-48 / 13) false)
              (Tree.witness (64 / 25) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-64 / 17) false)
              (Tree.witness (11 / 96) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 5) false)
              (Tree.split
                (Tree.witness (-192 / 53) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 37) false)
                    (Tree.witness (-64 / 17) false))
                  (Tree.witness (-192 / 55) false))))
            (Tree.witness (-48 / 13) false))
          (Tree.witness (-4) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 71) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-4) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-48 / 11) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (96 / 37) false)
                    (Tree.witness (1 / 16) false)))
                (Tree.witness (64 / 25) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 19) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 25) false)
                  (Tree.witness (-64 / 17) false))
                (Tree.split
                  (Tree.witness (8 / 3) false)
                  (Tree.witness (-6 / 5) true))))
            (Tree.split
              (Tree.witness (-24 / 7) false)
              (Tree.split
                (Tree.witness (-192 / 47) false)
                (Tree.witness (96 / 37) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 53) false)
              (Tree.split
                (Tree.witness (-64 / 15) false)
                (Tree.split
                  (Tree.witness (1 / 12) false)
                  (Tree.witness (-4) false))))
            (Tree.witness (-192 / 47) false))))))

private theorem cover5RRLLLRLRL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover5RRLLLRLRLTree (by decide +kernel)

private def cover5RRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 17) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-96 / 23) false))
        (Tree.witness (-48 / 13) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 5) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 19) true)))
          (Tree.witness (-24 / 5) false))
        (Tree.witness (-64 / 15) false))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 41) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 23) false)
              (Tree.witness (12 / 5) false))
            (Tree.split
              (Tree.witness (-192 / 43) false)
              (Tree.witness (192 / 85) false))))
        (Tree.witness (-192 / 41) false))))

private theorem cover5RRLLLRLRR : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover5RRLLLRLRRTree (by decide +kernel)


private theorem cover5RRLLLRLR : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5RRLLLRLRL) (hr.symm ▸ cover5RRLLLRLRR)


private theorem cover5RRLLLRL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5RRLLLRLL) (hr.symm ▸ cover5RRLLLRLR)

private def cover5RRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 31) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.witness (-32 / 9) false))
            (Tree.witness (-64 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.split
                (Tree.witness (-64 / 61) true)
                (Tree.witness (-4) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-64 / 19) false)
                  (Tree.witness (-1) true)))
              (Tree.witness (-192 / 173) true)))))
      (Tree.split
        (Tree.witness (-48 / 13) false)
        (Tree.split
          (Tree.witness (-192 / 41) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.witness (-192 / 43) false))
            (Tree.witness (-32 / 7) false)))))
    (Tree.witness (-192 / 47) false))

private theorem cover5RRLLLRR : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover5RRLLLRRTree (by decide +kernel)


private theorem cover5RRLLLR : Exterior false true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5RRLLLRL) (hr.symm ▸ cover5RRLLLRR)


private theorem cover5RRLLL : Exterior false true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover5RRLLLL) (hr.symm ▸ cover5RRLLLR)

private def cover5RRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (12 / 5) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 27) false)
                (Tree.witness (-23 / 24) true))
              (Tree.witness (-23 / 24) true)))
          (Tree.witness (96 / 41) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 85) false)
                (Tree.witness (12) true))
              (Tree.split
                (Tree.witness (16 / 7) false)
                (Tree.witness (-187 / 192) true))))
          (Tree.witness (192 / 85) false)))
      (Tree.split
        (Tree.witness (-163 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 13) true)
            (Tree.witness (-23 / 24) true))
          (Tree.witness (48 / 5) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 27) false)
            (Tree.witness (-23 / 24) true))
          (Tree.witness (192 / 83) false)))
      (Tree.witness (-85 / 96) true)))

private theorem cover5RRLLRLLLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover5RRLLRLLLLLTree (by decide +kernel)

private def cover5RRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-185 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 15) false)
              (Tree.witness (-181 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 23) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 23) false)
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-1 / 3) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (32 / 15) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 91) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (192 / 91) false))
                  (Tree.witness (2) false)))
              (Tree.split
                (Tree.witness (32 / 15) false)
                (Tree.witness (-1) true))))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (48 / 5) true))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (24 / 11) false)
            (Tree.witness (-1) true))))
      (Tree.witness (-1) true)))

private theorem cover5RRLLRLLLLR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover5RRLLRLLLLRTree (by decide +kernel)


private theorem cover5RRLLRLLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RRLLRLLLLL) (hr.symm ▸ cover5RRLLRLLLLR)

private def cover5RRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (16 / 7) false)
        (Tree.witness (64 / 7) true))
      (Tree.witness (64 / 29) false))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 15) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 96) true)
            (Tree.witness (2) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 95) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 31) false)
                  (Tree.witness (-63 / 64) true))
                (Tree.witness (-1) true)))
            (Tree.witness (96 / 47) false))))
      (Tree.split
        (Tree.witness (24 / 11) false)
        (Tree.witness (-191 / 192) true))))

private theorem cover5RRLLRLLLR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover5RRLLRLLLRTree (by decide +kernel)


private theorem cover5RRLLRLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RRLLRLLLL) (hr.symm ▸ cover5RRLLRLLLR)

private def cover5RRLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 7) true)
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 24) true)
                    (Tree.witness (192 / 19) true))
                  (Tree.witness (11 / 192) false)))))
          (Tree.witness (64 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.witness (11 / 192) false))
          (Tree.split
            (Tree.witness (192 / 17) true)
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.witness (192 / 23) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 5) true)
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (96 / 11) true))
                (Tree.witness (-1) true))))
          (Tree.witness (32 / 3) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 19) true)
            (Tree.split
              (Tree.witness (96 / 11) true)
              (Tree.split
                (Tree.witness (5 / 96) false)
                (Tree.witness (48 / 7) true))))
          (Tree.witness (96 / 11) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (32 / 3) true))
              (Tree.witness (7 / 96) false))
            (Tree.witness (11 / 192) false))
          (Tree.witness (192 / 89) false))
        (Tree.witness (1 / 12) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 48) true)
                  (Tree.witness (7 / 96) false))
                (Tree.witness (-185 / 192) true)))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (32 / 3) true)
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.witness (-181 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.witness (-96 / 23) false))
              (Tree.witness (13 / 192) false))
            (Tree.witness (3 / 64) false))
          (Tree.split
            (Tree.witness (8) true)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (96 / 13) true))
                  (Tree.witness (5 / 192) false)))))))))

private theorem cover5RRLLRLLRLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover5RRLLRLLRLLTree (by decide +kernel)

private def cover5RRLLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (96 / 49) false))
              (Tree.witness (-19 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 95) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (7 / 192) false))))
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.witness (-1) true))))
      (Tree.witness (192 / 103) false))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (96 / 13) true))
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 48) false)
                (Tree.witness (96 / 13) true))
              (Tree.witness (-21 / 64) true))))
        (Tree.witness (-17 / 48) true))))

private theorem cover5RRLLRLLRLRLL : Exterior false true false (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 cover5RRLLRLLRLRLLTree (by decide +kernel)

private def cover5RRLLRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (96 / 11) true)))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (96 / 11) true)))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (64 / 9) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 23) true)
                  (Tree.witness (-1 / 3) true))
                (Tree.witness (192 / 23) true)))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (192 / 23) true))))
          (Tree.witness (-192 / 191) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (192 / 31) true))
          (Tree.split
            (Tree.witness (5 / 192) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (1 / 48) false))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.witness (-1) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (8) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.witness (5 / 192) false))
            (Tree.witness (192 / 29) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.witness (32 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.witness (48 / 7) true)
                  (Tree.witness (-21 / 64) true)))
              (Tree.witness (-23 / 64) true))
            (Tree.split
              (Tree.witness (-192 / 187) true)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.witness (64 / 11) true))))))))

private theorem cover5RRLLRLLRLRLR : Exterior false true false (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 cover5RRLLRLLRLRLRTree (by decide +kernel)


private theorem cover5RRLLRLLRLRL : Exterior false true false (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover5RRLLRLLRLRLL) (hr.symm ▸ cover5RRLLRLLRLRLR)

private def cover5RRLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 192) false)
        (Tree.witness (192 / 101) false))
      (Tree.witness (1 / 96) false))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.witness (1 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 32) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (1 / 64) false)))
            (Tree.witness (1 / 32) false))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.witness (-192 / 185) true))
            (Tree.witness (1 / 192) false))))))

private theorem cover5RRLLRLLRLRR : Exterior false true false (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover5RRLLRLLRLRRTree (by decide +kernel)


private theorem cover5RRLLRLLRLR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover5RRLLRLLRLRL) (hr.symm ▸ cover5RRLLRLLRLRR)


private theorem cover5RRLLRLLRL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RRLLRLLRLL) (hr.symm ▸ cover5RRLLRLLRLR)

private def cover5RRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 43) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.witness (48 / 23) false))
            (Tree.witness (64 / 9) true)))
        (Tree.witness (96 / 13) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 25) false)
        (Tree.split
          (Tree.witness (192 / 103) false)
          (Tree.witness (32 / 5) true)))
      (Tree.split
        (Tree.witness (64 / 33) false)
        (Tree.split
          (Tree.witness (192 / 101) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.split
                  (Tree.witness (64 / 33) false)
                  (Tree.split
                    (Tree.witness (64 / 33) false)
                    (Tree.split
                      (Tree.witness (1 / 64) false)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 35) false)
                  (Tree.split
                    (Tree.witness (192 / 107) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 31) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-1 / 192) false)))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.witness (192 / 103) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-1 / 96) false)
                      (Tree.witness (192 / 103) false))))))
            (Tree.witness (48 / 25) false))))))

private theorem cover5RRLLRLLRR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover5RRLLRLLRRTree (by decide +kernel)


private theorem cover5RRLLRLLR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RRLLRLLRL) (hr.symm ▸ cover5RRLLRLLRR)


private theorem cover5RRLLRLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RRLLRLLL) (hr.symm ▸ cover5RRLLRLLR)

private def cover5RRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.witness (-185 / 192) true))))
          (Tree.split
            (Tree.witness (-59 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (2 / 3) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (-64 / 17) false)
                (Tree.witness (-1) true)))))
        (Tree.witness (-187 / 192) true))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-167 / 192) true)
            (Tree.witness (64 / 7) true))
          (Tree.split
            (Tree.witness (-163 / 192) true)
            (Tree.witness (8) true)))
        (Tree.witness (-43 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (-63 / 64) true)
              (Tree.witness (-61 / 64) true)))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))))

private theorem cover5RRLLRLRL : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5RRLLRLRLTree (by decide +kernel)

private def cover5RRLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 3) true)
            (Tree.split
              (Tree.witness (64 / 7) true)
              (Tree.witness (-1) true)))
          (Tree.witness (64 / 7) true))
        (Tree.witness (6) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 19) false)
            (Tree.witness (-1) true))
          (Tree.witness (48 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 13) false)
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-96 / 95) true)
                    (Tree.witness (-96 / 23) false)))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-48 / 11) false)))))
          (Tree.witness (64 / 9) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 49) false)
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (-192 / 53) false)
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (1 / 24) false))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (-48 / 13) false)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-32 / 7) false))
                (Tree.witness (-96 / 23) false))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-24 / 7) false)
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 53) false)
            (Tree.witness (-1) true))
          (Tree.witness (-4) false)))))

private theorem cover5RRLLRLRRLL : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover5RRLLRLRRLLTree (by decide +kernel)

private def cover5RRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (8) true)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (6) true)
              (Tree.witness (-1) true))
            (Tree.witness (-192 / 187) true))
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-64 / 63) true))))))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-24 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (6) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (96 / 17) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.witness (-96 / 89) true))
              (Tree.witness (-1) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (192 / 31) true)))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))))
      (Tree.witness (-1) true)))

private theorem cover5RRLLRLRRLR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover5RRLLRLRRLRTree (by decide +kernel)


private theorem cover5RRLLRLRRL : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RRLLRLRRLL) (hr.symm ▸ cover5RRLLRLRRLR)

private def cover5RRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 23) true)
      (Tree.split
        (Tree.witness (64 / 9) true)
        (Tree.witness (-32 / 7) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (8) true)
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.witness (-1) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.split
                (Tree.witness (107 / 192) false)
                (Tree.witness (-1) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-95 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (64 / 11) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-32 / 7) false))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (96 / 17) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-64 / 63) true)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 15) false)
              (Tree.witness (-192 / 187) true))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5RRLLRLRRR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover5RRLLRLRRRTree (by decide +kernel)


private theorem cover5RRLLRLRR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RRLLRLRRL) (hr.symm ▸ cover5RRLLRLRRR)


private theorem cover5RRLLRLR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RRLLRLRL) (hr.symm ▸ cover5RRLLRLRR)


private theorem cover5RRLLRL : Exterior false true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RRLLRLL) (hr.symm ▸ cover5RRLLRLR)

private def cover5RRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 27) false)
          (Tree.witness (-187 / 192) true))
        (Tree.witness (16 / 7) false))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.witness (192 / 85) false)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 43) false)
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))))

private theorem cover5RRLLRRLL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover5RRLLRRLLTree (by decide +kernel)

private def cover5RRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 16) false)
            (Tree.witness (192 / 83) false))
          (Tree.witness (3 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 12) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 83) false)
                  (Tree.witness (-5 / 6) true))
                (Tree.split
                  (Tree.witness (12 / 5) false)
                  (Tree.witness (-175 / 192) true)))
              (Tree.witness (-1) true)))
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.witness (-192 / 47) false))
                (Tree.split
                  (Tree.witness (1 / 16) false)
                  (Tree.witness (-64 / 15) false)))
              (Tree.witness (5 / 96) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 27) false)
          (Tree.witness (7 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (96 / 43) false))
          (Tree.split
            (Tree.witness (3 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 16) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (13 / 192) false)
                      (Tree.witness (-64 / 15) false))
                    (Tree.witness (5 / 96) false)))
                (Tree.split
                  (Tree.witness (13 / 192) false)
                  (Tree.split
                    (Tree.witness (96 / 41) false)
                    (Tree.witness (5 / 96) false))))
              (Tree.witness (5 / 192) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 96) false)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (1 / 192) false)))
      (Tree.split
        (Tree.witness (-1 / 96) false)
        (Tree.witness (-1) true))))

private theorem cover5RRLLRRLRL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover5RRLLRRLRLTree (by decide +kernel)

private def cover5RRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (24 / 11) false)
        (Tree.split
          (Tree.witness (24 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 43) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 23) false)
                  (Tree.witness (32 / 5) true))
                (Tree.split
                  (Tree.witness (192 / 89) false)
                  (Tree.split
                    (Tree.witness (192 / 89) false)
                    (Tree.split
                      (Tree.witness (5 / 192) false)
                      (Tree.witness (-64 / 13) false))))))
            (Tree.witness (48 / 7) true))))
      (Tree.split
        (Tree.witness (192 / 85) false)
        (Tree.split
          (Tree.witness (16 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 83) false)
                  (Tree.witness (-64 / 15) false))
                (Tree.witness (16 / 7) false))
              (Tree.witness (32 / 15) false))
            (Tree.witness (192 / 89) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 95) false)
        (Tree.split
          (Tree.witness (-95 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (2) false)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.split
                      (Tree.witness (-1 / 192) false)
                      (Tree.witness (192 / 97) false))))
                (Tree.witness (96 / 49) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 25) false)
                  (Tree.witness (-64 / 63) true))
                (Tree.witness (32 / 17) false)))
            (Tree.witness (96 / 49) false))))
      (Tree.witness (96 / 49) false)))

private theorem cover5RRLLRRLRR : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover5RRLLRRLRRTree (by decide +kernel)


private theorem cover5RRLLRRLR : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RRLLRRLRL) (hr.symm ▸ cover5RRLLRRLRR)


private theorem cover5RRLLRRL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RRLLRRLL) (hr.symm ▸ cover5RRLLRRLR)

private def cover5RRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-173 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 15) false)
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.witness (-4) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (7 / 192) false))
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true)))))
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) true)
                (Tree.witness (-48 / 11) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 12) false)
                      (Tree.witness (-50000000 / 38852541) true))
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.split
                  (Tree.witness (-48 / 11) false)
                  (Tree.witness (-1) true))))
            (Tree.witness (-50000000 / 38852541) true)))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.witness (-24 / 5) false))
            (Tree.witness (-24 / 5) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 12) true)
                (Tree.witness (-175 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 23) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.witness (-24 / 5) false))
                      (Tree.witness (-192 / 43) false))
                    (Tree.split
                      (Tree.witness (192 / 91) false)
                      (Tree.witness (-24 / 5) false))))
                (Tree.witness (-192 / 37) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.witness (-179 / 192) true))
              (Tree.witness (-192 / 41) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1) true)
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (-96 / 17) false)))
                      (Tree.witness (-1) true))
                    (Tree.witness (-1) true))
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (48 / 25) false))
                  (Tree.witness (-1) true))))
            (Tree.witness (-1) true))
          (Tree.witness (-1) true)))))

private theorem cover5RRLLRRR : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover5RRLLRRRTree (by decide +kernel)


private theorem cover5RRLLRR : Exterior false true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RRLLRRL) (hr.symm ▸ cover5RRLLRRR)


private theorem cover5RRLLR : Exterior false true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5RRLLRL) (hr.symm ▸ cover5RRLLRR)


private theorem cover5RRLL : Exterior false true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5RRLLL) (hr.symm ▸ cover5RRLLR)

public theorem cover5RRLL_checked : Exterior false true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover5RRLL

end CFM.Six.PhaseCover
