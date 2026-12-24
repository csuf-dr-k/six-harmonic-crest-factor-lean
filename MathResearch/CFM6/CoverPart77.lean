module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 35) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-3) true)
          (Tree.split
            (Tree.witness (-11 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 23) true)
                (Tree.witness (-23 / 96) true))
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-3 / 16) true)))))
        (Tree.witness (-192 / 61) true)))
    (Tree.witness (-64 / 17) true))

private theorem cover3LLLLRLL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover3LLLLRLLTree (by decide +kernel)

private def cover3LLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 47) false)
    (Tree.witness (-192 / 59) true))

private theorem cover3LLLLRLRLL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover3LLLLRLRLLTree (by decide +kernel)

private def cover3LLLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 67) true)
          (Tree.split
            (Tree.witness (7 / 8) false)
            (Tree.witness (-192 / 61) true)))
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.witness (5 / 6) false)
            (Tree.witness (-3) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (91 / 96) false)
            (Tree.witness (-16 / 5) true))
          (Tree.split
            (Tree.witness (161 / 192) false)
            (Tree.split
              (Tree.witness (185 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 48) false)
                  (Tree.witness (-32 / 9) true))
                (Tree.witness (85 / 96) false)))))
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.split
            (Tree.witness (155 / 192) false)
            (Tree.split
              (Tree.witness (-32 / 9) true)
              (Tree.split
                (Tree.witness (-96 / 29) true)
                (Tree.witness (41 / 48) false)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 139) false)
          (Tree.split
            (Tree.split
              (Tree.witness (83 / 96) false)
              (Tree.split
                (Tree.witness (-11 / 48) true)
                (Tree.witness (55 / 64) false)))
            (Tree.witness (-1 / 4) true)))
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.witness (157 / 192) false)
            (Tree.split
              (Tree.witness (-16 / 5) true)
              (Tree.split
                (Tree.witness (-23 / 96) true)
                (Tree.witness (-96 / 67) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (85 / 96) false))
              (Tree.witness (-64 / 47) false))
            (Tree.witness (-96 / 67) false))
          (Tree.split
            (Tree.witness (5 / 6) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.split
                    (Tree.witness (-64 / 45) false)
                    (Tree.witness (-1 / 4) true)))
                (Tree.witness (57 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 4) true)
                  (Tree.split
                    (Tree.witness (-192 / 137) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (59 / 64) false)))))
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.split
            (Tree.witness (51 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 131) false)
                (Tree.witness (163 / 192) false))
              (Tree.witness (-96 / 65) false)))))))

private theorem cover3LLLLRLRLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover3LLLLRLRLRLTree (by decide +kernel)

private def cover3LLLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 25) true)
    (Tree.split
      (Tree.witness (-24 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 21) false)
            (Tree.witness (-192 / 55) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 179) false))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-3 / 2) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-96 / 25) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (-96 / 65) false)
          (Tree.split
            (Tree.witness (-192 / 121) false)
            (Tree.witness (-64 / 17) true))))))

private theorem cover3LLLLRLRLRR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover3LLLLRLRLRRTree (by decide +kernel)


private theorem cover3LLLLRLRLR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLLLRLRLRL) (hr.symm ▸ cover3LLLLRLRLRR)


private theorem cover3LLLLRLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLLLRLRLL) (hr.symm ▸ cover3LLLLRLRLR)

private def cover3LLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 35) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.split
                (Tree.witness (151 / 192) false)
                (Tree.witness (-192 / 133) false)))
            (Tree.witness (-192 / 137) false)))
        (Tree.witness (-192 / 137) false))
      (Tree.witness (-64 / 17) true)))

private theorem cover3LLLLRLRR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover3LLLLRLRRTree (by decide +kernel)


private theorem cover3LLLLRLR : Exterior true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLLLRLRL) (hr.symm ▸ cover3LLLLRLRR)


private theorem cover3LLLLRL : Exterior true false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLLLRLL) (hr.symm ▸ cover3LLLLRLR)

private def cover3LLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 71) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-48 / 17) true)))
            (Tree.witness (-64 / 47) false))))
      (Tree.witness (-64 / 21) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 96) true)
                  (Tree.split
                    (Tree.witness (-43 / 192) true)
                    (Tree.witness (-96 / 71) false)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-25 / 96) true))
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-41 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-192 / 65) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (15679283 / 100000000) false)))))
                (Tree.witness (-192 / 67) true))
              (Tree.witness (-7 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-47 / 192) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-192 / 61) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.split
        (Tree.witness (-49 / 192) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-16 / 5) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover3LLLLRRLL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover3LLLLRRLLTree (by decide +kernel)

private def cover3LLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 143) false)
    (Tree.witness (-192 / 61) true))

private theorem cover3LLLLRRLRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover3LLLLRRLRLTree (by decide +kernel)

private def cover3LLLLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 71) false)
        (Tree.witness (-13 / 64) true))
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.witness (-35 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.witness (151 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 24) true)
                (Tree.witness (-96 / 71) false))
              (Tree.witness (-96 / 71) false)))
          (Tree.witness (-41 / 192) true)))
      (Tree.witness (-32 / 23) false)))

private theorem cover3LLLLRRLRRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover3LLLLRRLRRLLTree (by decide +kernel)

private def cover3LLLLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-96 / 29) true)
            (Tree.witness (-64 / 47) false)))
        (Tree.witness (-192 / 65) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-35 / 192) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-13 / 64) true))
                (Tree.witness (-13 / 64) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-32 / 9) true))
                (Tree.witness (13 / 96) false)))))
        (Tree.witness (-43 / 192) true)))
    (Tree.split
      (Tree.witness (-192 / 137) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-19 / 96) true))
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.witness (-37 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 96) true)
                      (Tree.witness (-37 / 48) true))
                    (Tree.witness (-19 / 24) true))
                  (Tree.split
                    (Tree.witness (-19 / 96) true)
                    (Tree.split
                      (Tree.witness (-3 / 16) true)
                      (Tree.witness (-51 / 64) true))))
                (Tree.witness (-17 / 96) true))
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.witness (-11 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-151 / 192) true)
                  (Tree.witness (-192 / 139) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (47 / 64) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-13 / 64) true)))
              (Tree.split
                (Tree.witness (-157 / 192) true)
                (Tree.split
                  (Tree.witness (-25 / 32) true)
                  (Tree.split
                    (Tree.witness (-5 / 24) true)
                    (Tree.witness (-157 / 192) true)))))))
        (Tree.split
          (Tree.witness (-5 / 24) true)
          (Tree.split
            (Tree.witness (-37 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.witness (-23 / 96) true))
              (Tree.witness (-96 / 65) false)))))))

private theorem cover3LLLLRRLRRLRL : Exterior true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover3LLLLRRLRRLRLTree (by decide +kernel)

private def cover3LLLLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 139) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-11 / 48) true))
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (143 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-64 / 47) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-32 / 23) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 48) true)
            (Tree.witness (-192 / 133) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.witness (-49 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-16 / 11) false))))))
    (Tree.split
      (Tree.witness (-64 / 47) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-192 / 137) false)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-155 / 192) true))
            (Tree.witness (-19 / 24) true)))
        (Tree.witness (-16 / 11) false))))

private theorem cover3LLLLRRLRRLRR : Exterior true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 2 cover3LLLLRRLRRLRRTree (by decide +kernel)


private theorem cover3LLLLRRLRRLR : Exterior true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3LLLLRRLRRLRL) (hr.symm ▸ cover3LLLLRRLRRLRR)


private theorem cover3LLLLRRLRRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLLLRRLRRLL) (hr.symm ▸ cover3LLLLRRLRRLR)

private def cover3LLLLRRLRRRTree : Tree :=
  (Tree.witness (-48 / 13) true)

private theorem cover3LLLLRRLRRR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover3LLLLRRLRRRTree (by decide +kernel)


private theorem cover3LLLLRRLRR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLLLRRLRRL) (hr.symm ▸ cover3LLLLRRLRRR)


private theorem cover3LLLLRRLR : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLLLRRLRL) (hr.symm ▸ cover3LLLLRRLRR)


private theorem cover3LLLLRRL : Exterior true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLLLRRLL) (hr.symm ▸ cover3LLLLRRLR)

private def cover3LLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 71) false)
    (Tree.split
      (Tree.witness (-32 / 23) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.split
            (Tree.witness (-149 / 192) true)
            (Tree.witness (-96 / 67) false)))
        (Tree.witness (-149 / 192) true))))

private theorem cover3LLLLRRRLLL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover3LLLLRRRLLLTree (by decide +kernel)

private def cover3LLLLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 61) true)
    (Tree.witness (-192 / 131) false))

private theorem cover3LLLLRRRLLRL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover3LLLLRRRLLRLTree (by decide +kernel)

private def cover3LLLLRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 61) true)
        (Tree.split
          (Tree.witness (-192 / 61) true)
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.witness (-16 / 5) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 45) false)
          (Tree.split
            (Tree.witness (-96 / 31) true)
            (Tree.witness (-96 / 65) false)))
        (Tree.witness (-192 / 55) true)))
    (Tree.witness (-192 / 131) false))

private theorem cover3LLLLRRRLLRRL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 cover3LLLLRRRLLRRLTree (by decide +kernel)

private def cover3LLLLRRRLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 137) false)
    (Tree.split
      (Tree.witness (-96 / 67) false)
      (Tree.witness (-3 / 4) true)))

private theorem cover3LLLLRRRLLRRRLLL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 cover3LLLLRRRLLRRRLLLTree (by decide +kernel)

private def cover3LLLLRRRLLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-96 / 65) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 131) false)
          (Tree.witness (64 / 43) false))
        (Tree.witness (-32 / 21) false))
      (Tree.witness (-192 / 133) false)))

private theorem cover3LLLLRRRLLRRRLLRL : Exterior true false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 cover3LLLLRRRLLRRRLLRLTree (by decide +kernel)

private def cover3LLLLRRRLLRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 11) false)
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-5 / 12) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-85 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 133) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 192) true)
              (Tree.witness (-192 / 133) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.witness (-37 / 96) true))
                (Tree.witness (-3 / 2) false))
              (Tree.witness (-16 / 11) false))))
        (Tree.witness (-19 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 45) false)
        (Tree.witness (-11 / 24) true))
      (Tree.witness (-96 / 65) false)))

private theorem cover3LLLLRRRLLRRRLLRRL : Exterior true false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 cover3LLLLRRRLLRRRLLRRLTree (by decide +kernel)

private def cover3LLLLRRRLLRRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-192 / 131) false))
            (Tree.witness (-45 / 64) true))
          (Tree.witness (-35 / 48) true))
        (Tree.witness (-71 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.witness (-3 / 2) false)))
          (Tree.witness (192 / 131) false))
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.witness (-137 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 2) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.split
                  (Tree.witness (-64 / 43) false)
                  (Tree.witness (-49 / 64) true))))
            (Tree.witness (-49 / 64) true))
          (Tree.witness (-25 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 96) true)
              (Tree.split
                (Tree.witness (-64 / 43) false)
                (Tree.witness (-77 / 192) true)))
            (Tree.witness (-64 / 43) false))
          (Tree.split
            (Tree.witness (16 / 11) false)
            (Tree.witness (-192 / 125) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 12) true)
                    (Tree.witness (-17 / 24) true))
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-83 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.split
                      (Tree.witness (-35 / 96) true)
                      (Tree.witness (-47 / 64) true)))
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.witness (-73 / 96) true)))
                (Tree.witness (-79 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 48) true)
                (Tree.witness (-7 / 16) true))
              (Tree.split
                (Tree.witness (-192 / 127) false)
                (Tree.witness (-77 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.witness (16 / 11) false))
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (24 / 17) false)))
            (Tree.witness (-3 / 4) true))))))

private theorem cover3LLLLRRRLLRRRLLRRRL : Exterior true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 cover3LLLLRRRLLRRRLLRRRLTree (by decide +kernel)

private def cover3LLLLRRRLLRRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-3 / 2) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-47 / 64) true)
      (Tree.split
        (Tree.witness (-192 / 131) false)
        (Tree.witness (-137 / 192) true))))

private theorem cover3LLLLRRRLLRRRLLRRRR : Exterior true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-7 / 8), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-7 / 8), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 3 cover3LLLLRRRLLRRRLLRRRRTree (by decide +kernel)


private theorem cover3LLLLRRRLLRRRLLRRR : Exterior true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (-7 / 8), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLLLRRRLLRRRLLRRRL) (hr.symm ▸ cover3LLLLRRRLLRRRLLRRRR)


private theorem cover3LLLLRRRLLRRRLLRR : Exterior true false false (⟨(-1 / 8), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 8), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLLLRRRLLRRRLLRRL) (hr.symm ▸ cover3LLLLRRRLLRRRLLRRR)


private theorem cover3LLLLRRRLLRRRLLR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover3LLLLRRRLLRRRLLRL) (hr.symm ▸ cover3LLLLRRRLLRRRLLRR)


private theorem cover3LLLLRRRLLRRRLL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLLLRRRLLRRRLLL) (hr.symm ▸ cover3LLLLRRRLLRRRLLR)

private def cover3LLLLRRRLLRRRLRLTree : Tree :=
  (Tree.witness (-3 / 2) false)

private theorem cover3LLLLRRRLLRRRLRL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 cover3LLLLRRRLLRRRLRLTree (by decide +kernel)

private def cover3LLLLRRRLLRRRLRRLTree : Tree :=
  (Tree.witness (-192 / 127) false)

private theorem cover3LLLLRRRLLRRRLRRL : Exterior true false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 cover3LLLLRRRLLRRRLRRLTree (by decide +kernel)

private def cover3LLLLRRRLLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 43) false)
        (Tree.witness (-73 / 192) true))
      (Tree.split
        (Tree.witness (-192 / 127) false)
        (Tree.witness (-73 / 192) true)))
    (Tree.witness (-64 / 43) false))

private theorem cover3LLLLRRRLLRRRLRRRL : Exterior true false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 cover3LLLLRRRLLRRRLRRRLTree (by decide +kernel)

private def cover3LLLLRRRLLRRRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 43) false)
      (Tree.split
        (Tree.witness (-32 / 21) false)
        (Tree.witness (-151 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 21) false)
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.witness (-48 / 31) false))
          (Tree.witness (-3 / 2) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 127) false)
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (-143 / 192) true)))
              (Tree.witness (-19 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.witness (-73 / 96) true))))
              (Tree.witness (-37 / 96) true)))
          (Tree.witness (-192 / 125) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 31) false)
                  (Tree.witness (-25 / 32) true))
                (Tree.witness (-151 / 192) true))
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-35 / 96) true)
                    (Tree.witness (-73 / 96) true))
                  (Tree.witness (-149 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 31) false)
                (Tree.witness (-151 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (24 / 17) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-35 / 96) true)
                    (Tree.split
                      (Tree.witness (-3 / 4) true)
                      (Tree.split
                        (Tree.witness (-25 / 32) true)
                        (Tree.witness (-73 / 192) true))))
                  (Tree.witness (-149 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.split
                (Tree.witness (-32 / 21) false)
                (Tree.witness (-25 / 32) true)))
            (Tree.witness (-64 / 41) false))))))

private theorem cover3LLLLRRRLLRRRLRRRRLL : Exterior true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) 4 cover3LLLLRRRLLRRRLRRRRLLTree (by decide +kernel)

private def cover3LLLLRRRLLRRRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 31) false)
    (Tree.split
      (Tree.witness (-48 / 31) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-67 / 192) true)
          (Tree.witness (-192 / 125) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 125) false)
                (Tree.split
                  (Tree.witness (-96 / 61) false)
                  (Tree.witness (-13 / 16) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.witness (32 / 23) false)
                    (Tree.witness (-192 / 125) false)))
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-51 / 64) true)
                        (Tree.witness (192 / 137) false))
                      (Tree.split
                        (Tree.witness (-51 / 64) true)
                        (Tree.witness (-17 / 48) true)))
                    (Tree.witness (-19 / 24) true)))))
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (-96 / 61) false))))))
          (Tree.witness (-48 / 31) false)))))

private theorem cover3LLLLRRRLLRRRLRRRRLR : Exterior true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) 4 cover3LLLLRRRLLRRRLRRRRLRTree (by decide +kernel)


private theorem cover3LLLLRRRLLRRRLRRRRL : Exterior true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-5 / 8), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-5 / 8), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLLLRRRLLRRRLRRRRLL) (hr.symm ▸ cover3LLLLRRRLLRRRLRRRRLR)

private def cover3LLLLRRRLLRRRLRRRRRTree : Tree :=
  (Tree.witness (-192 / 127) false)

private theorem cover3LLLLRRRLLRRRLRRRRR : Exterior true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 3 cover3LLLLRRRLLRRRLRRRRRTree (by decide +kernel)


private theorem cover3LLLLRRRLLRRRLRRRR : Exterior true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-7 / 8), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 8), (0), (-7 / 8), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLLLRRRLLRRRLRRRRL) (hr.symm ▸ cover3LLLLRRRLLRRRLRRRRR)


private theorem cover3LLLLRRRLLRRRLRRR : Exterior true false false (⟨(-1 / 8), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 8), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 8), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLLLRRRLLRRRLRRRL) (hr.symm ▸ cover3LLLLRRRLLRRRLRRRR)


private theorem cover3LLLLRRRLLRRRLRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 (hl.symm ▸ cover3LLLLRRRLLRRRLRRL) (hr.symm ▸ cover3LLLLRRRLLRRRLRRR)


private theorem cover3LLLLRRRLLRRRLR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLLLRRRLLRRRLRL) (hr.symm ▸ cover3LLLLRRRLLRRRLRR)


private theorem cover3LLLLRRRLLRRRL : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLLLRRRLLRRRLL) (hr.symm ▸ cover3LLLLRRRLLRRRLR)

private def cover3LLLLRRRLLRRRRTree : Tree :=
  (Tree.witness (-192 / 131) false)

private theorem cover3LLLLRRRLLRRRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 3 cover3LLLLRRRLLRRRRTree (by decide +kernel)


private theorem cover3LLLLRRRLLRRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-3 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-3 / 4), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLLLRRRLLRRRL) (hr.symm ▸ cover3LLLLRRRLLRRRR)


private theorem cover3LLLLRRRLLRR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLLLRRRLLRRL) (hr.symm ▸ cover3LLLLRRRLLRRR)


private theorem cover3LLLLRRRLLR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3LLLLRRRLLRL) (hr.symm ▸ cover3LLLLRRRLLRR)


private theorem cover3LLLLRRRLL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLLLRRRLLL) (hr.symm ▸ cover3LLLLRRRLLR)

private def cover3LLLLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 137) false)
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 192) true)
                (Tree.witness (157 / 192) false))
              (Tree.witness (5 / 6) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 139) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-64 / 47) false))))
          (Tree.split
            (Tree.witness (-16 / 11) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-16 / 11) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 35) false)
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.witness (5 / 48) false))
                (Tree.witness (-96 / 71) false))))
          (Tree.witness (-96 / 67) false))
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 48) false)
            (Tree.witness (19 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-15 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (167 / 192) false)
                    (Tree.witness (-1 / 4) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-96 / 67) false)
                  (Tree.witness (5 / 64) false))))
            (Tree.split
              (Tree.witness (-1 / 4) true)
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.split
                  (Tree.witness (-16 / 11) false)
                  (Tree.witness (-23 / 96) true)))))))
      (Tree.split
        (Tree.witness (-48 / 35) false)
        (Tree.split
          (Tree.witness (163 / 192) false)
          (Tree.witness (-96 / 65) false)))))

private theorem cover3LLLLRRRLRLL : Exterior true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover3LLLLRRRLRLLTree (by decide +kernel)

private def cover3LLLLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-96 / 65) false)
            (Tree.witness (1 / 12) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-24 / 17) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.witness (3 / 32) false))
            (Tree.witness (7 / 96) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-149 / 192) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-192 / 131) false)
            (Tree.witness (1 / 12) false)))
        (Tree.witness (5 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-151 / 192) true)
          (Tree.witness (-96 / 67) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 192) false)
              (Tree.witness (167 / 192) false))
            (Tree.witness (1 / 12) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 192) false)
                (Tree.witness (-192 / 133) false))
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (-192 / 131) false)))
            (Tree.witness (1 / 16) false))))))

private theorem cover3LLLLRRRLRLR : Exterior true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 1 cover3LLLLRRRLRLRTree (by decide +kernel)


private theorem cover3LLLLRRRLRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3LLLLRRRLRLL) (hr.symm ▸ cover3LLLLRRRLRLR)

private def cover3LLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-16 / 11) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 125) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-192 / 121) false)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-64 / 41) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-32 / 21) false))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 43) false)
            (Tree.witness (-32 / 9) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 21) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 96) false)
                  (Tree.witness (-3 / 2) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 125) false)
                    (Tree.witness (3 / 64) false))
                  (Tree.witness (-32 / 21) false))))
            (Tree.split
              (Tree.witness (-96 / 61) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (-96 / 61) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 61) false)
                      (Tree.split
                        (Tree.witness (-96 / 61) false)
                        (Tree.split
                          (Tree.witness (-23 / 64) true)
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-192 / 121) false)
                                (Tree.witness (-17 / 48) true))
                              (Tree.witness (-67 / 192) true))
                            (Tree.witness (-96 / 61) false)))))
                    (Tree.witness (-5 / 16) true))
                  (Tree.witness (-96 / 61) false)))))
          (Tree.split
            (Tree.witness (1 / 16) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-32 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 31) false)
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.witness (-192 / 125) false))))
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-96 / 61) false))
                (Tree.witness (-64 / 39) false))))))))

private theorem cover3LLLLRRRLRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover3LLLLRRRLRRTree (by decide +kernel)


private theorem cover3LLLLRRRLR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3LLLLRRRLRL) (hr.symm ▸ cover3LLLLRRRLRR)


private theorem cover3LLLLRRRL : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3LLLLRRRLL) (hr.symm ▸ cover3LLLLRRRLR)

private def cover3LLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-24 / 17) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.witness (11 / 96) false))
                (Tree.witness (-192 / 131) false)))
            (Tree.witness (-24 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 64) true)
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.witness (-192 / 131) false)))
            (Tree.witness (-27 / 32) true))))
      (Tree.witness (-192 / 121) false)))

private theorem cover3LLLLRRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover3LLLLRRRRTree (by decide +kernel)


private theorem cover3LLLLRRR : Exterior true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3LLLLRRRL) (hr.symm ▸ cover3LLLLRRRR)


private theorem cover3LLLLRR : Exterior true false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3LLLLRRL) (hr.symm ▸ cover3LLLLRRR)


private theorem cover3LLLLR : Exterior true false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3LLLLRL) (hr.symm ▸ cover3LLLLRR)

public theorem cover3LLLLR_checked : Exterior true false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := cover3LLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (192 / 41) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLRLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (192 / 41) true))))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-60607241 / 100000000) true)))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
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
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLRTree : Tree :=
  (Tree.split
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
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-17 / 64) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-17 / 64) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-19 / 64) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-19 / 64) true)
                          (Tree.witness (-60607241 / 100000000) true)))))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.split
                      (Tree.witness (-29 / 48) true)
                      (Tree.witness (-21 / 64) true)))))
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-115 / 192) true))))
            (Tree.witness (-67 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.witness (-37 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-19 / 32) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-17 / 48) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.witness (-29 / 48) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-17 / 48) true)))
        (Tree.split
          (Tree.witness (-113 / 192) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-23 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1 / 3) true)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 71) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))))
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
                        (Tree.witness (-48 / 37) false)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (-96 / 35) true))
                            (Tree.witness (-50000000 / 18699419) true))
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.split
                          (Tree.witness (-96 / 35) true)
                          (Tree.witness (-59 / 96) true)))))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-60607241 / 100000000) true))))
                  (Tree.witness (-50000000 / 38852541) false))))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-5 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-59 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-31 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-5 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-59 / 192) true))))))
    (Tree.witness (-1 / 3) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-59 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-7 / 24) true))
                  (Tree.witness (-64 / 49) false))
                (Tree.witness (-192 / 149) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 35) true)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-29 / 96) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-29 / 96) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-7 / 24) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-29 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-7 / 24) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-55 / 192) true)))
              (Tree.witness (-64 / 49) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-19 / 64) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-7 / 24) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-9 / 32) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-19 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-19 / 64) true))
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 71) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-21 / 64) true))
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.witness (-59 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (32 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (-64 / 49) false)))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (32 / 7) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-29 / 96) true))))
                  (Tree.witness (32 / 7) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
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
                        (Tree.witness (-29 / 96) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-29 / 96) true)))
                    (Tree.witness (-48 / 37) false))
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.witness (192 / 41) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.witness (-115 / 192) true))
          (Tree.witness (192 / 43) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-31 / 96) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-64 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1 / 3) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-31 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-21 / 64) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-31 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-29 / 96) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-31 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-5 / 16) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-31 / 96) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-1 / 3) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-5 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-59 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-19 / 64) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-19 / 64) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.split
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
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-29 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-5 / 16) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (19 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (19 / 32), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.witness (-1 / 3) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 35) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (19 / 32), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (19 / 32), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.witness (32 / 7) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-21 / 64) true))))
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1 / 3) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-31 / 96) true))))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-60607241 / 100000000) true))))))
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
                  (Tree.witness (-1 / 3) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-31 / 96) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLR_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLR

end CFM.Six.PhaseCover
