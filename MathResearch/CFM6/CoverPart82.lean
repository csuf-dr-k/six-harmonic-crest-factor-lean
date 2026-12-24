module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (77 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 7) true)
                  (Tree.witness (-1 / 6) true))
                (Tree.witness (79 / 96) false)))
            (Tree.split
              (Tree.witness (13 / 16) false)
              (Tree.witness (-8) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (151 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 55) false)
                  (Tree.witness (-35 / 192) true))
                (Tree.witness (19 / 24) false)))
            (Tree.split
              (Tree.witness (77 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-8) true)
                  (Tree.split
                    (Tree.witness (-96 / 13) true)
                    (Tree.split
                      (Tree.witness (-17 / 96) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-5 / 32) true)
                          (Tree.witness (143 / 192) false))
                        (Tree.witness (-17 / 96) true)))))
                (Tree.witness (96 / 29) false))))))
      (Tree.witness (96 / 29) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 65) false)
              (Tree.witness (-11 / 64) true))
            (Tree.witness (192 / 67) false))
          (Tree.split
            (Tree.witness (-13 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 96) true)
                (Tree.witness (-16) true))
              (Tree.witness (-7 / 48) true)))))
      (Tree.witness (96 / 29) false)))

private theorem cover3LLRRLLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover3LLRRLLLTree (by decide +kernel)

private def cover3LLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 25) true)
            (Tree.split
              (Tree.witness (77 / 96) false)
              (Tree.witness (-96 / 11) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (77 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 13) true)
                  (Tree.split
                    (Tree.witness (-64 / 9) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 13) true)
                        (Tree.split
                          (Tree.witness (-29 / 192) true)
                          (Tree.witness (-8) true)))
                      (Tree.witness (-96 / 11) true))))
                (Tree.witness (79 / 96) false)))
            (Tree.split
              (Tree.witness (19 / 24) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 11) true)
                  (Tree.split
                    (Tree.witness (-192 / 19) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (151 / 192) false)
                        (Tree.witness (-32 / 3) true))
                      (Tree.split
                        (Tree.witness (-37 / 48) true)
                        (Tree.split
                          (Tree.witness (-53 / 64) true)
                          (Tree.witness (49 / 64) false))))))
                (Tree.witness (19 / 24) false))))))
      (Tree.split
        (Tree.witness (-32 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 59) false)
            (Tree.witness (149 / 192) false))
          (Tree.witness (149 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 7) true)
        (Tree.split
          (Tree.witness (-64 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 23) true)
                  (Tree.split
                    (Tree.witness (-64 / 7) true)
                    (Tree.split
                      (Tree.witness (-11 / 64) true)
                      (Tree.witness (-96 / 7) true))))
                (Tree.witness (-32 / 3) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 3) true)
                  (Tree.witness (-17 / 96) true))
                (Tree.witness (-12) true)))
            (Tree.witness (-64 / 3) true))))
      (Tree.witness (-16) true)))

private theorem cover3LLRRLLR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover3LLRRLLRTree (by decide +kernel)


private theorem cover3LLRRLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3LLRRLLL) (hr.symm ▸ cover3LLRRLLR)

public theorem cover3LLRRLL_checked : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := cover3LLRRLL
private def cover5LLRRRRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 192) true)
        (Tree.split
          (Tree.witness (-15 / 64) true)
          (Tree.split
            (Tree.witness (-41 / 192) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 4) true)
                  (Tree.witness (1 / 6) false))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-15 / 64) true)
        (Tree.split
          (Tree.witness (-41 / 192) true)
          (Tree.split
            (Tree.witness (-5 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (17 / 96) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRLLLLRLL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-64 / 29) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 85) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-32 / 15) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-96 / 43) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-24 / 11) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-96 / 43) true))
                      (Tree.witness (-24 / 11) true)))
                  (Tree.split
                    (Tree.witness (-24 / 11) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-24 / 11) true))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (-16 / 7) true)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 85) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-12 / 5) true))
            (Tree.witness (-16 / 7) true)))
        (Tree.split
          (Tree.witness (-192 / 83) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 85) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-16 / 7) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRLLLLRLR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRLLLLRLL) (hr.symm ▸ cover5LLRRRRLLLLRLR)

public theorem cover5LLRRRRLLLLRL_checked : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := cover5LLRRRRLLLLRL
private def cover5LLRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-41 / 192) true)
    (Tree.split
      (Tree.witness (-5 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 79) true)
                      (Tree.split
                        (Tree.witness (-5 / 24) true)
                        (Tree.split
                          (Tree.witness (-13 / 64) true)
                          (Tree.witness (-50000000 / 18699419) true))))
                    (Tree.witness (-47 / 192) true))
                  (Tree.witness (-5 / 24) true))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 192) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 64) true)
                        (Tree.split
                          (Tree.witness (-37 / 192) true)
                          (Tree.witness (-192 / 77) true)))
                      (Tree.witness (35 / 192) false))
                    (Tree.witness (-49 / 192) true))
                  (Tree.witness (-13 / 64) true))
                (Tree.witness (-64 / 25) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 96) true)
            (Tree.split
              (Tree.witness (-11 / 48) true)
              (Tree.split
                (Tree.witness (-11 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRLLRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover5LLRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 25) true)
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-19 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 96) false)
          (Tree.witness (-49 / 192) true))
        (Tree.witness (-13 / 64) true))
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
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-49 / 192) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-12 / 5) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-16 / 13) false)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-64 / 25) true)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (-23 / 96) true))
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-50000000 / 18699419) true)))))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 18699419) true)))
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.witness (11 / 64) false))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRLLRLR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover5LLRRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRLLRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLRLL) (hr.symm ▸ cover5LLRRRRLLRLR)

private def cover5LLRRRRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRLLRR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover5LLRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRLLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLRL) (hr.symm ▸ cover5LLRRRRLLRR)

public theorem cover5LLRRRRLLR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := cover5LLRRRRLLR
private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 25) true)
            (Tree.witness (192 / 37) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.split
                      (Tree.witness (-1 / 4) true)
                      (Tree.witness (96 / 19) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (64 / 13) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-47 / 192) true)
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (31 / 192) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 51) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (64 / 13) true)))
                  (Tree.witness (64 / 13) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (96 / 19) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-50000000 / 18699419) true))))
                  (Tree.split
                    (Tree.witness (-192 / 73) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (64 / 13) true))))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-192 / 73) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 13) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 51) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-24 / 19) false)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRLR : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRLRLR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRLRRLRL_checked : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRLRRLRL
private def cover5LLRRRRRLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.witness (-119 / 192) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRLRLRLRLLR_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLR
private def cover5LLRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (8 / 5) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 107) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-19 / 64) true))
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 15) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.split
                              (Tree.witness (192 / 47) true)
                              (Tree.witness (-55 / 192) true)))
                          (Tree.witness (48 / 11) true)))
                      (Tree.witness (-5 / 16) true))))
                (Tree.witness (32 / 7) true)))
            (Tree.witness (4) true))))))

private theorem cover5LLRRRRRLRR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover5LLRRRRRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRLRR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := cover5LLRRRRRLRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 37) true)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 73) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 32) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-192 / 73) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.witness (-192 / 73) true))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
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
                    (Tree.split
                      (Tree.witness (-19 / 32) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-192 / 73) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-13 / 48) true)))
                    (Tree.witness (-60607241 / 100000000) true))))))
          (Tree.witness (-50000000 / 18699419) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 73) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-192 / 73) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-115 / 192) true)))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-17 / 64) true)
                          (Tree.witness (15679283 / 100000000) false))))
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-50000000 / 18699419) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLL
private def cover5LLRRRRRRRLRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-113 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-29 / 48) true))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-115 / 192) true))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.witness (-59 / 192) true))
        (Tree.split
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
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-19 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-115 / 192) true))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-25 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-50000000 / 38852541) false))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))))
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-25 / 96) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLLL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLLRTree : Tree :=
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
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-192 / 149) false)))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (5 / 32) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (5 / 32) false))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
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
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (192 / 41) true)))
      (Tree.witness (192 / 41) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (529 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (529 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-192 / 149) false))
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-192 / 149) false))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (5 / 32) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (5 / 32) false))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (529 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (529 / 1024), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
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
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-192 / 149) false))
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-50000000 / 38852541) false)))))
              (Tree.witness (-192 / 149) false))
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
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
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
              (Tree.witness (-192 / 149) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRLTree : Tree :=
  (Tree.witness (9 / 64) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (13 / 96) false))))
            (Tree.witness (25 / 192) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (9 / 64) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 145) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-4 / 3) false)
                      (Tree.witness (13 / 96) false))
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-53 / 192) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-31 / 48) true)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (-13 / 48) true))))))
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-53 / 192) true)))
                (Tree.witness (-4 / 3) false)))
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-53 / 192) true)
                          (Tree.witness (-125 / 192) true))
                        (Tree.witness (-125 / 192) true))
                      (Tree.witness (-125 / 192) true)))
                  (Tree.witness (13 / 96) false)))))
          (Tree.witness (-9 / 32) true))
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (25 / 192) false)))
    (Tree.split
      (Tree.witness (13 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-53 / 192) true))))
            (Tree.witness (25 / 192) false)))
        (Tree.witness (25 / 192) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRRRRRLR
private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (64 / 15) true))))
          (Tree.witness (192 / 43) true)))
      (Tree.witness (48 / 11) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (13 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.split
                        (Tree.witness (64 / 15) true)
                        (Tree.witness (25 / 192) false)))
                    (Tree.witness (48 / 11) true))
                  (Tree.witness (25 / 192) false))
                (Tree.witness (64 / 15) true))
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (48 / 11) true))
                  (Tree.witness (25 / 192) false)))))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (1 / 8) false)))))
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.witness (48 / 11) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-127 / 192) true))
          (Tree.witness (-2 / 3) true)))
      (Tree.witness (48 / 11) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.witness (-127 / 192) true))
                    (Tree.witness (-127 / 192) true)))
                (Tree.witness (48 / 11) true)))
            (Tree.witness (-96 / 71) false))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.witness (48 / 11) true))
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (25 / 192) false))))
            (Tree.witness (-127 / 192) true))
          (Tree.witness (-127 / 192) true)))
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.split
                        (Tree.witness (64 / 15) true)
                        (Tree.split
                          (Tree.witness (-21 / 32) true)
                          (Tree.witness (-9 / 32) true))))
                    (Tree.witness (48 / 11) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (-21 / 32) true))
                    (Tree.witness (-21 / 32) true)))
                (Tree.witness (64 / 15) true))))
          (Tree.witness (48 / 11) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-127 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-192 / 143) false))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (64 / 15) true)))
            (Tree.witness (-21 / 32) true))
          (Tree.witness (-21 / 32) true))))
    (Tree.split
      (Tree.witness (-125 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (64 / 15) true))
              (Tree.witness (-64 / 47) false))
            (Tree.witness (-192 / 143) false))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-192 / 143) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-125 / 192) true))
                    (Tree.witness (-21 / 32) true))))
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (64 / 15) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-127 / 192) true)
                          (Tree.witness (-55 / 192) true))
                        (Tree.split
                          (Tree.witness (-127 / 192) true)
                          (Tree.witness (-55 / 192) true))))
                    (Tree.witness (64 / 15) true)))))
            (Tree.witness (-64 / 47) false))
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.witness (-2 / 3) true))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 11) true)
    (Tree.split
      (Tree.witness (-125 / 192) true)
      (Tree.split
        (Tree.witness (-65 / 96) true)
        (Tree.witness (48 / 11) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-2 / 3) true))))
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-9 / 32) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (64 / 15) true))
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.witness (48 / 11) true))
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (-21 / 32) true))))))
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.witness (64 / 15) true))
                  (Tree.witness (25 / 192) false))
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-127 / 192) true)))))
      (Tree.split
        (Tree.witness (-127 / 192) true)
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-9 / 32) true)
                          (Tree.witness (-127 / 192) true))
                        (Tree.witness (-127 / 192) true))
                      (Tree.witness (-2 / 3) true))))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-43 / 64) true)))))
    (Tree.witness (-21 / 32) true))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 11) true)
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (48 / 11) true))
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (64 / 15) true)))
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.split
                          (Tree.witness (-55 / 192) true)
                          (Tree.witness (-21 / 32) true))))
                    (Tree.witness (-19 / 64) true))))
              (Tree.witness (64 / 15) true)))
          (Tree.witness (-19 / 64) true))))
    (Tree.witness (48 / 11) true))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (48 / 11) true)))
          (Tree.witness (-29 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-19 / 64) true))))
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (-19 / 64) true)))
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-21 / 32) true)))
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (-21 / 32) true)))
                    (Tree.witness (-19 / 64) true))
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.witness (-127 / 192) true))
                      (Tree.witness (-127 / 192) true))
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.witness (-21 / 32) true))
                      (Tree.witness (-127 / 192) true))
                    (Tree.witness (-19 / 64) true))))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.witness (64 / 15) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (-127 / 192) true))
                      (Tree.witness (-2 / 3) true))
                    (Tree.witness (-19 / 64) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.witness (-7 / 24) true))))
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-2 / 3) true))))
          (Tree.witness (-7 / 24) true))))
    (Tree.witness (64 / 15) true))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (25 / 192) false))
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (25 / 192) false)))
                (Tree.witness (48 / 11) true))))
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (64 / 15) true))
              (Tree.witness (25 / 192) false))))
        (Tree.witness (-192 / 143) false))
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.witness (-96 / 71) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (25 / 192) false)
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.witness (25 / 192) false)))
      (Tree.split
        (Tree.witness (13 / 96) false)
        (Tree.witness (-43 / 64) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (3 / 8), (25 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (3 / 8), (25 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.witness (-53 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-192 / 143) false))
                (Tree.witness (64 / 15) true)))
            (Tree.witness (-9 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (-192 / 143) false))))
            (Tree.witness (-55 / 192) true))))
      (Tree.witness (64 / 15) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (13 / 96) false))
            (Tree.witness (-55 / 192) true))
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.witness (-9 / 32) true))
                    (Tree.witness (-64 / 47) false)))
                (Tree.witness (64 / 15) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (13 / 96) false)))
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (-127 / 192) true))))
            (Tree.witness (-53 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-96 / 71) false))
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (-64 / 47) false)))
              (Tree.witness (25 / 192) false))
            (Tree.witness (-9 / 32) true))))
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (-127 / 192) true))
            (Tree.witness (64 / 15) true))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (25 / 64), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (25 / 64), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (3 / 8), (13 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (3 / 8), (13 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (25 / 64), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (3 / 8), (13 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 96) false)
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.witness (-192 / 143) false)))
      (Tree.witness (1 / 8) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-13 / 48) true)))
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.split
                  (Tree.witness (-64 / 47) false)
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (64 / 15) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-9 / 32) true))
            (Tree.witness (25 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.witness (25 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (48 / 11) true))))
            (Tree.witness (13 / 96) false))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (51 / 64), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (51 / 64), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (51 / 64), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (51 / 64), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 71) false)
    (Tree.split
      (Tree.witness (-64 / 47) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.witness (-127 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-96 / 71) false)))
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.split
                        (Tree.witness (-127 / 192) true)
                        (Tree.witness (-55 / 192) true)))
                    (Tree.witness (-21 / 32) true)))))
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-96 / 71) false)))
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (-55 / 192) true))
                      (Tree.witness (-53 / 192) true))
                    (Tree.witness (-64 / 47) false))))))
          (Tree.witness (-96 / 71) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-96 / 71) false))
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-2 / 3) true))
                  (Tree.witness (-2 / 3) true)))))
          (Tree.witness (-127 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (51 / 64), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (51 / 64), (3 / 8), (13 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 143) false)
    (Tree.split
      (Tree.witness (-96 / 71) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-96 / 71) false)))))
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-53 / 192) true)))
          (Tree.witness (-192 / 143) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 47) false)
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-2 / 3) true)
                        (Tree.witness (-53 / 192) true))
                      (Tree.witness (25 / 192) false))
                    (Tree.witness (-127 / 192) true))
                  (Tree.witness (-127 / 192) true))))
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (25 / 192) false))))
          (Tree.witness (-96 / 71) false)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (51 / 64), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (51 / 64), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (51 / 64), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (51 / 64), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 15) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-2 / 3) true))
          (Tree.witness (-43 / 64) true))
        (Tree.witness (64 / 15) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-65 / 96) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.witness (-2 / 3) true)))
      (Tree.split
        (Tree.witness (-65 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 47) false)
            (Tree.witness (64 / 15) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (96 / 23) true)))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-65 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-9 / 32) true))
                  (Tree.witness (1 / 8) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.witness (64 / 15) true))
                      (Tree.witness (13 / 96) false)))
                  (Tree.witness (25 / 192) false)))
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.witness (64 / 15) true))
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (-127 / 192) true))))))
            (Tree.witness (25 / 192) false)))
        (Tree.witness (1 / 8) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-9 / 32) true)
                          (Tree.witness (-127 / 192) true))
                        (Tree.witness (-127 / 192) true))
                      (Tree.witness (-127 / 192) true)))
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (-125 / 192) true))
                      (Tree.witness (-21 / 32) true))))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-2 / 3) true)))
        (Tree.split
          (Tree.witness (-65 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.witness (1 / 8) false)))
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-2 / 3) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-43 / 64) true))))
      (Tree.witness (-65 / 96) true)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (48 / 11) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-9 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (96 / 23) true))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 47) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (64 / 15) true)
                          (Tree.split
                            (Tree.witness (-127 / 192) true)
                            (Tree.witness (-55 / 192) true)))
                        (Tree.witness (-21 / 32) true))
                      (Tree.witness (-127 / 192) true)))
                  (Tree.witness (-9 / 32) true))))))
        (Tree.witness (-19 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-64 / 47) false)))
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (64 / 15) true)))
                  (Tree.witness (-7 / 24) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.split
                          (Tree.witness (64 / 15) true)
                          (Tree.witness (-53 / 192) true)))))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (-96 / 71) false))
                      (Tree.split
                        (Tree.witness (96 / 23) true)
                        (Tree.witness (-2 / 3) true))))
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (-64 / 47) false)
                  (Tree.witness (-55 / 192) true))))))
        (Tree.witness (-19 / 64) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 11) true)
    (Tree.split
      (Tree.witness (48 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (-2 / 3) true))
                  (Tree.witness (64 / 15) true))))
            (Tree.witness (48 / 11) true)))
        (Tree.witness (64 / 15) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.witness (96 / 23) true)))
      (Tree.witness (-29 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.witness (-9 / 32) true))))
        (Tree.witness (25 / 192) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-19 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-127 / 192) true)))
              (Tree.witness (-19 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-2 / 3) true))
                  (Tree.witness (-2 / 3) true)))
              (Tree.witness (-55 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-127 / 192) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-19 / 64) true))
            (Tree.witness (-9 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-7 / 24) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-2 / 3) true)))))
          (Tree.witness (-127 / 192) true))))
    (Tree.witness (-7 / 24) true))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (51 / 64), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (51 / 64), (13 / 32), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-127 / 192) true))
                  (Tree.witness (-127 / 192) true)))
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.witness (-9 / 32) true))
                      (Tree.witness (25 / 192) false))))
                (Tree.witness (1 / 8) false))
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-2 / 3) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-2 / 3) true))
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-9 / 32) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-7 / 24) true))
            (Tree.witness (25 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-9 / 32) true))
            (Tree.witness (1 / 8) false))
          (Tree.split
            (Tree.witness (-21 / 32) true)
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-2 / 3) true)))))))
    (Tree.witness (-7 / 24) true))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (51 / 64), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (51 / 64), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 3 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (51 / 64), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 3 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (51 / 64), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (39 / 64), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (39 / 64), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 15) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.witness (-2 / 3) true))
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.witness (-2 / 3) true)))))
            (Tree.witness (64 / 15) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (25 / 192) false))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-65 / 96) true)))
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.witness (-2 / 3) true))
                  (Tree.witness (-19 / 64) true))))
            (Tree.witness (64 / 15) true))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRRR)

public theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRLLRRRRLLRR

end CFM.Six.PhaseCover
