module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-35 / 96) true)
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRLLRLLL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover5LLRLLRLLLTree (by decide +kernel)

private def cover5LLRLLRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-43 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 109) true)
                (Tree.witness (-43 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-16 / 9) true)
                  (Tree.witness (16) true))
                (Tree.split
                  (Tree.witness (-96 / 53) true)
                  (Tree.split
                    (Tree.witness (96 / 5) true)
                    (Tree.witness (-85 / 192) true))))))
          (Tree.witness (-83 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.witness (-29 / 64) true)
              (Tree.witness (16) true)))
          (Tree.witness (-43 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-79 / 192) true)
                      (Tree.witness (-192 / 107) true))
                    (Tree.witness (-29 / 64) true))
                  (Tree.witness (-83 / 192) true))
                (Tree.witness (-7 / 16) true))))
          (Tree.witness (-11 / 24) true))
        (Tree.witness (-83 / 192) true))))

private theorem cover5LLRLLRLLRLLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover5LLRLLRLLRLLLLLTree (by decide +kernel)

private def cover5LLRLLRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-91 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 11) true)
                    (Tree.witness (-192 / 107) true))
                  (Tree.witness (16) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 13) true)
                    (Tree.witness (-15 / 32) true))
                  (Tree.witness (64 / 5) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.witness (-1 / 2) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 103) true)
                  (Tree.split
                    (Tree.witness (64 / 5) true)
                    (Tree.witness (-1) false)))
                (Tree.split
                  (Tree.witness (-192 / 101) true)
                  (Tree.split
                    (Tree.witness (23 / 96) false)
                    (Tree.witness (-95 / 192) true))))))
          (Tree.witness (-24 / 13) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.witness (-192 / 103) true)
                (Tree.witness (7 / 32) false)))
            (Tree.witness (11 / 48) false))
          (Tree.witness (-47 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15 / 64) false)
                    (Tree.witness (-47 / 96) true))
                  (Tree.witness (-91 / 192) true))
                (Tree.witness (-31 / 64) true)))
            (Tree.witness (11 / 48) false))
          (Tree.witness (-49 / 96) true)))))

private theorem cover5LLRLLRLLRLLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 cover5LLRLLRLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRLLRLLRLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRLLRLLRLLLLL) (hr.symm ▸ cover5LLRLLRLLRLLLLR)

private def cover5LLRLLRLLRLLLRTree : Tree :=
  (Tree.witness (-15 / 32) true)

private theorem cover5LLRLLRLLRLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover5LLRLLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRLLRLLRLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRLLRLLRLLLL) (hr.symm ▸ cover5LLRLLRLLRLLLR)

private def cover5LLRLLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24) true)
              (Tree.witness (-89 / 192) true))
            (Tree.witness (-7 / 16) true))
          (Tree.witness (-29 / 64) true)))
      (Tree.split
        (Tree.witness (-33 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 96) true)
                  (Tree.witness (192 / 11) true))
                (Tree.split
                  (Tree.witness (-97 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (16) true)
                        (Tree.witness (-1) false))
                      (Tree.witness (192 / 13) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (47 / 192) false)
                        (Tree.witness (-49 / 96) true))
                      (Tree.witness (-1 / 2) true)))))
              (Tree.witness (-1 / 2) true))
            (Tree.split
              (Tree.witness (64 / 5) true)
              (Tree.witness (-25 / 48) true)))
          (Tree.witness (-47 / 96) true))))
    (Tree.witness (-95 / 192) true))

private theorem cover5LLRLLRLLRLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover5LLRLLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRLLRLLRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRLLRLLRLLL) (hr.symm ▸ cover5LLRLLRLLRLLR)

private def cover5LLRLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-85 / 192) true)
        (Tree.witness (23 / 96) false))
      (Tree.witness (-49 / 96) true))
    (Tree.witness (-23 / 48) true))

private theorem cover5LLRLLRLLRLR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover5LLRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRLLRLLRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRLLRLLRLL) (hr.symm ▸ cover5LLRLLRLLRLR)

private def cover5LLRLLRLLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (16) true)
                    (Tree.witness (-67 / 192) true))
                  (Tree.witness (192 / 13) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-17 / 48) true))
        (Tree.split
          (Tree.witness (16) true)
          (Tree.witness (-3 / 8) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 7) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (16) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-11 / 32) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRLLRLLRRLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover5LLRLLRLLRRLLLLTree (by decide +kernel)

private def cover5LLRLLRLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 17) true)
            (Tree.split
              (Tree.witness (-24 / 13) true)
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.witness (-24 / 13) true))))
          (Tree.witness (48 / 5) true))
        (Tree.split
          (Tree.witness (-32 / 17) true)
          (Tree.split
            (Tree.witness (-64 / 33) true)
            (Tree.split
              (Tree.witness (-48 / 25) true)
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (-192 / 101) true))))))
      (Tree.witness (-32 / 17) true))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 25) true)
              (Tree.witness (192 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (-32 / 17) true))
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.split
                  (Tree.witness (64 / 5) true)
                  (Tree.witness (-64 / 33) true)))))
          (Tree.witness (192 / 19) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 17) true)
            (Tree.split
              (Tree.witness (-24 / 13) true)
              (Tree.witness (-11 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 25) true)
              (Tree.witness (192 / 19) true))
            (Tree.split
              (Tree.witness (-192 / 97) true)
              (Tree.split
                (Tree.witness (12) true)
                (Tree.witness (-27 / 64) true)))))
        (Tree.witness (-96 / 49) true))))

private theorem cover5LLRLLRLLRRLLLRLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover5LLRLLRLLRRLLLRLLTree (by decide +kernel)

private def cover5LLRLLRLLRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 17) true)
            (Tree.split
              (Tree.witness (12) true)
              (Tree.witness (-192 / 103) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (-64 / 35) true))
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.witness (-192 / 101) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.witness (-64 / 33) true))
            (Tree.witness (48 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (-1 / 4) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 101) true)))
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-48 / 25) true)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 25) true)
          (Tree.witness (7 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 49) true)
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.witness (-64 / 33) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.split
                    (Tree.witness (-13 / 64) true)
                    (Tree.witness (41 / 192) false)))
                (Tree.witness (7 / 32) false))
              (Tree.witness (-192 / 101) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (192 / 19) true))
                (Tree.witness (41 / 192) false))
              (Tree.witness (-96 / 49) true))))))
    (Tree.witness (-96 / 49) true))

private theorem cover5LLRLLRLLRRLLLRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1), (-7 / 8), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1), (-7 / 8), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover5LLRLLRLLRRLLLRLRLTree (by decide +kernel)

private def cover5LLRLLRLLRRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 13) true)
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.witness (-64 / 33) true)))
          (Tree.witness (64 / 5) true))
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 24) false)
            (Tree.witness (-29 / 64) true))
          (Tree.witness (43 / 192) false)))
      (Tree.split
        (Tree.witness (12) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 5) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.witness (13 / 64) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (12) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 48) false)
            (Tree.witness (-192 / 101) true))
          (Tree.split
            (Tree.witness (11 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 192) true)
                (Tree.witness (192 / 17) true))
              (Tree.witness (43 / 192) false))))
        (Tree.witness (5 / 24) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 17) true)
            (Tree.split
              (Tree.witness (192 / 19) true)
              (Tree.witness (-2) true)))
          (Tree.witness (192 / 19) true))
        (Tree.split
          (Tree.split
            (Tree.witness (43 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 32) false)
                (Tree.witness (96 / 11) true))
              (Tree.witness (7 / 32) false)))
          (Tree.split
            (Tree.witness (7 / 32) false)
            (Tree.split
              (Tree.witness (192 / 19) true)
              (Tree.witness (7 / 32) false)))))))

private theorem cover5LLRLLRLLRRLLLRLRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 3 cover5LLRLLRLLRRLLLRLRRLTree (by decide +kernel)

private def cover5LLRLLRLLRRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-15 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-96 / 49) true))
            (Tree.witness (-7 / 16) true))
          (Tree.witness (-37 / 96) true))
        (Tree.witness (-79 / 192) true)))
    (Tree.split
      (Tree.witness (-48 / 25) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 49) true)
                (Tree.witness (48 / 5) true))
              (Tree.witness (-192 / 97) true))
            (Tree.witness (-64 / 33) true)))
        (Tree.split
          (Tree.witness (-64 / 33) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 97) true)
                    (Tree.witness (192 / 19) true))
                  (Tree.witness (-83 / 192) true)))
              (Tree.witness (-96 / 47) true))
            (Tree.witness (-47 / 96) true))))))

private theorem cover5LLRLLRLLRRLLLRLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 8), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 8), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 3 cover5LLRLLRLLRRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRLLRLLRRLLLRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 8), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 8), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRLLRLLRRLLLRLRRL) (hr.symm ▸ cover5LLRLLRLLRRLLLRLRRR)


private theorem cover5LLRLLRLLRRLLLRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1), (-7 / 8), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRLLRLLRRLLLRLRL) (hr.symm ▸ cover5LLRLLRLLRRLLLRLRR)


private theorem cover5LLRLLRLLRRLLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRLLRLLRRLLLRLL) (hr.symm ▸ cover5LLRLLRLLRRLLLRLR)

private def cover5LLRLLRLLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 24) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-96 / 49) true)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (48 / 5) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 47) true)
              (Tree.split
                (Tree.witness (-192 / 95) true)
                (Tree.split
                  (Tree.witness (192 / 19) true)
                  (Tree.witness (-192 / 95) true))))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 32) true)
              (Tree.split
                (Tree.witness (-7 / 32) true)
                (Tree.split
                  (Tree.witness (-5 / 24) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-2) true)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-192 / 95) true)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (192 / 23) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 95) true))
                  (Tree.witness (-192 / 97) true))
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.witness (-48 / 23) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 23) true))
                  (Tree.witness (-2) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 23) true)
                        (Tree.split
                          (Tree.witness (-96 / 47) true)
                          (Tree.witness (192 / 23) true)))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-64 / 31) true)))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRLLRLLRRLLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 cover5LLRLLRLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRLLRLLRRLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRLLRLLRRLLLRL) (hr.symm ▸ cover5LLRLLRLLRRLLLRR)


private theorem cover5LLRLLRLLRRLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRLLRLLRRLLLL) (hr.symm ▸ cover5LLRLLRLLRRLLLR)

private def cover5LLRLLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-73 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 25) true)
        (Tree.split
          (Tree.witness (-192 / 103) true)
          (Tree.witness (-15 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 23) true))
            (Tree.witness (-32 / 15) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 95) true))
            (Tree.witness (-19 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-192 / 95) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-83 / 192) true))))))

private theorem cover5LLRLLRLLRRLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover5LLRLLRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRLLRLLRRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRLLRLLRRLLL) (hr.symm ▸ cover5LLRLLRLLRRLLR)

private def cover5LLRLLRLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 7) true)
      (Tree.witness (-23 / 64) true))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRLLRLLRRLRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover5LLRLLRLLRRLRLLTree (by decide +kernel)

private def cover5LLRLLRLLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (12) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16) true)
                  (Tree.witness (-1) false))
                (Tree.witness (-15 / 32) true))
              (Tree.witness (-91 / 192) true))
            (Tree.witness (192 / 17) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 191) false)
                (Tree.split
                  (Tree.witness (64 / 5) true)
                  (Tree.witness (-1) false)))
              (Tree.split
                (Tree.witness (-192 / 97) true)
                (Tree.witness (-97 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 95) true)
                (Tree.witness (192 / 17) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.witness (-192 / 97) true))
                (Tree.witness (192 / 19) true))))))
      (Tree.witness (48 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.split
                    (Tree.witness (64 / 5) true)
                    (Tree.witness (43 / 192) false)))
                (Tree.witness (64 / 5) true))
              (Tree.witness (13 / 64) false))
            (Tree.witness (192 / 19) true)))
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.split
            (Tree.witness (-49 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.witness (-89 / 192) true))
                (Tree.split
                  (Tree.witness (192 / 17) true)
                  (Tree.witness (-1 / 2) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 24) true)
                    (Tree.split
                      (Tree.witness (-33 / 64) true)
                      (Tree.split
                        (Tree.witness (64 / 7) true)
                        (Tree.witness (5 / 24) false))))
                  (Tree.witness (-49 / 96) true))
                (Tree.witness (-95 / 192) true))))))
      (Tree.split
        (Tree.witness (64 / 5) true)
        (Tree.split
          (Tree.witness (-91 / 192) true)
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.witness (-49 / 96) true)))))))

private theorem cover5LLRLLRLLRRLRLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRLLRLLRRLRLRLTree (by decide +kernel)

private def cover5LLRLLRLLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 5) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 19) true)
                  (Tree.split
                    (Tree.witness (-19 / 48) true)
                    (Tree.split
                      (Tree.witness (-96 / 47) true)
                      (Tree.witness (96 / 11) true))))
                (Tree.witness (48 / 5) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 95) true)
                          (Tree.witness (-23 / 48) true))
                        (Tree.witness (-47 / 96) true))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (96 / 11) true)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (48 / 5) true)))

private theorem cover5LLRLLRLLRRLRLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 cover5LLRLLRLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRLLRLLRRLRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRLLRLLRRLRLRL) (hr.symm ▸ cover5LLRLLRLLRRLRLRR)


private theorem cover5LLRLLRLLRRLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRLLRLLRRLRLL) (hr.symm ▸ cover5LLRLLRLLRRLRLR)

private def cover5LLRLLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-27 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.witness (-192 / 185) false))
            (Tree.witness (-1) false))
          (Tree.witness (-31 / 64) true))
        (Tree.witness (-1 / 2) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 31) true)
                  (Tree.split
                    (Tree.witness (-192 / 95) true)
                    (Tree.split
                      (Tree.witness (96 / 11) true)
                      (Tree.witness (-15 / 32) true))))
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-79 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 19) true)
                      (Tree.witness (-95 / 192) true))
                    (Tree.witness (-89 / 192) true)))
                (Tree.witness (96 / 11) true)))
            (Tree.witness (-7 / 16) true)))
        (Tree.witness (-3 / 8) true))))

private theorem cover5LLRLLRLLRRLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover5LLRLLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRLLRLLRRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRLLRLLRRLRL) (hr.symm ▸ cover5LLRLLRLLRRLRR)


private theorem cover5LLRLLRLLRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRLLRLLRRLL) (hr.symm ▸ cover5LLRLLRLLRRLR)

private def cover5LLRLLRLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 48) true)
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRLLRLLRRRLLL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover5LLRLLRLLRRRLLLTree (by decide +kernel)

private def cover5LLRLLRLLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (7 / 32) false)))
                (Tree.witness (5 / 24) false))
              (Tree.witness (35 / 192) false)))
          (Tree.witness (5 / 24) false))
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.witness (-192 / 101) true)))
      (Tree.split
        (Tree.witness (13 / 64) false)
        (Tree.split
          (Tree.witness (-29 / 64) true)
          (Tree.split
            (Tree.witness (-25 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 49) true)
                (Tree.split
                  (Tree.witness (19 / 96) false)
                  (Tree.witness (-33 / 64) true)))
              (Tree.witness (35 / 192) false))))))
    (Tree.witness (3 / 16) false))

private theorem cover5LLRLLRLLRRRLLRL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRLLRLLRRRLLRLTree (by decide +kernel)

private def cover5LLRLLRLLRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-192 / 95) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.split
                    (Tree.witness (19 / 96) false)
                    (Tree.witness (-47 / 192) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (13 / 64) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (13 / 64) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 49) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-2) true))
                (Tree.witness (-96 / 49) true)))
            (Tree.split
              (Tree.witness (-96 / 49) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (37 / 192) false))
                (Tree.witness (-96 / 49) true))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-25 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 11) true)
                (Tree.split
                  (Tree.witness (-23 / 96) true)
                  (Tree.split
                    (Tree.witness (19 / 96) false)
                    (Tree.witness (-49 / 192) true))))
              (Tree.split
                (Tree.witness (192 / 19) true)
                (Tree.split
                  (Tree.witness (48 / 5) true)
                  (Tree.split
                    (Tree.witness (37 / 192) false)
                    (Tree.witness (-11 / 48) true)))))
            (Tree.witness (35 / 192) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-2) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-96 / 47) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.split
                    (Tree.witness (41 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-25 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (-19 / 48) true))
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.witness (-43 / 96) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRLLRLLRRRLLRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 1 cover5LLRLLRLLRRRLLRRLTree (by decide +kernel)

private def cover5LLRLLRLLRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.witness (-7 / 32) true)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (17 / 96) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 96) false)
        (Tree.witness (35 / 192) false))
      (Tree.split
        (Tree.witness (-5 / 12) true)
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRLLRLLRRRLLRRR : Exterior false true false (⟨(-1 / 8), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 1 cover5LLRLLRLLRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRLLRLLRRRLLRR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRLLRLLRRRLLRRL) (hr.symm ▸ cover5LLRLLRLLRRRLLRRR)


private theorem cover5LLRLLRLLRRRLLR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRLLRLLRRRLLRL) (hr.symm ▸ cover5LLRLLRLLRRRLLRR)


private theorem cover5LLRLLRLLRRRLL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 4), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRLLRLLRRRLLL) (hr.symm ▸ cover5LLRLLRLLRRRLLR)

private def cover5LLRLLRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-83 / 192) true)
    (Tree.split
      (Tree.witness (-31 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 31) true))
            (Tree.witness (-43 / 96) true))
          (Tree.witness (-5 / 12) true))
        (Tree.witness (-5 / 12) true))))

private theorem cover5LLRLLRLLRRRLR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 3 cover5LLRLLRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRLLRLLRRRL : Exterior false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRLLRLLRRRLL) (hr.symm ▸ cover5LLRLLRLLRRRLR)

private def cover5LLRLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-31 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.witness (37 / 192) false))
              (Tree.witness (-49 / 96) true)))
          (Tree.witness (11 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 5) true)
                    (Tree.witness (11 / 64) false))
                  (Tree.witness (192 / 23) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-77 / 192) true)
                          (Tree.split
                            (Tree.witness (19 / 96) false)
                            (Tree.witness (8) true)))
                        (Tree.witness (-7 / 16) true))
                      (Tree.split
                        (Tree.witness (64 / 7) true)
                        (Tree.witness (-31 / 64) true)))
                    (Tree.witness (35 / 192) false))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 11) true)
                    (Tree.witness (-95 / 192) true))
                  (Tree.witness (8) true)))))
          (Tree.witness (1 / 6) false))))
    (Tree.witness (-85 / 192) true))

private theorem cover5LLRLLRLLRRRR : Exterior false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover5LLRLLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRLLRLLRRR : Exterior false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRLLRLLRRRL) (hr.symm ▸ cover5LLRLLRLLRRRR)


private theorem cover5LLRLLRLLRR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRLLRLLRRL) (hr.symm ▸ cover5LLRLLRLLRRR)


private theorem cover5LLRLLRLLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRLLRLLRL) (hr.symm ▸ cover5LLRLLRLLRR)


private theorem cover5LLRLLRLL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRLLRLLL) (hr.symm ▸ cover5LLRLLRLLR)

private def cover5LLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 32) true)
    (Tree.split
      (Tree.witness (-33 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.witness (-24 / 11) true)))
            (Tree.witness (-11 / 24) true))
          (Tree.witness (-29 / 64) true))
        (Tree.witness (-89 / 192) true))))

private theorem cover5LLRLLRLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover5LLRLLRLRTree (by decide +kernel)


private theorem cover5LLRLLRL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRLLRLL) (hr.symm ▸ cover5LLRLLRLR)

private def cover5LLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (-83 / 192) true)))
          (Tree.split
            (Tree.witness (-83 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-95 / 192) true)
                  (Tree.witness (24) true))
                (Tree.witness (-89 / 192) true))
              (Tree.witness (-25 / 48) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (64 / 5) true))
              (Tree.witness (-19 / 48) true))
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.witness (12) true))))
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 13) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (12) true))
              (Tree.witness (-25 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 64) true)
            (Tree.split
              (Tree.witness (96 / 7) true)
              (Tree.witness (-35 / 64) true)))
          (Tree.witness (-25 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.split
                (Tree.witness (-83 / 192) true)
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 19) true)
                        (Tree.witness (-91 / 192) true))
                      (Tree.witness (192 / 19) true))
                    (Tree.witness (-29 / 64) true)))))
            (Tree.witness (32 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 17) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.split
                    (Tree.witness (48 / 5) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (48 / 5) true)))))
              (Tree.witness (-15 / 32) true))
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.witness (-11 / 24) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-97 / 192) true)
        (Tree.witness (-77 / 192) true))
      (Tree.witness (-91 / 192) true)))

private theorem cover5LLRLLRR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover5LLRLLRRTree (by decide +kernel)


private theorem cover5LLRLLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRLLRL) (hr.symm ▸ cover5LLRLLRR)

public theorem cover5LLRLLR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover5LLRLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.split
      (Tree.witness (-192 / 149) false)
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
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-192 / 149) false)
                          (Tree.witness (-39 / 64) true)))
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
                            (Tree.witness (-60607241 / 100000000) true)))))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-50000000 / 38852541) false)
                                  (Tree.witness (-1638027 / 6250000) true))
                                (Tree.witness (-48 / 37) false))
                              (Tree.witness (-50000000 / 38852541) false))
                            (Tree.witness (-39 / 64) true))
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRRRTree : Tree :=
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-192 / 149) false)
                          (Tree.witness (-39 / 64) true)))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (-192 / 149) false)
                          (Tree.witness (15679283 / 100000000) false))))
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-39 / 64) true))))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-50000000 / 38852541) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLLTree : Tree :=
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
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLL_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (33 / 64), (133 / 256), (19 / 32), (77 / 128), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (192 / 41) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (192 / 41) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRLTree : Tree :=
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
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (-48 / 37) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (-59 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (192 / 41) true))))))
    (Tree.witness (192 / 41) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-119 / 192) true))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (192 / 41) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (29 / 192) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-119 / 192) true)
                          (Tree.witness (192 / 41) true))
                        (Tree.witness (-48 / 37) false)))
                    (Tree.witness (192 / 41) true))))))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (29 / 192) false)
                          (Tree.witness (192 / 41) true))))
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-119 / 192) true)
                          (Tree.witness (192 / 41) true))
                        (Tree.witness (29 / 192) false)))
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (192 / 41) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-59 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (32 / 7) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (192 / 41) true)))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (192 / 41) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (192 / 41) true)))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (192 / 41) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (32 / 7) true))))
        (Tree.witness (-48 / 37) false)))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-119 / 192) true)
          (Tree.witness (192 / 41) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-119 / 192) true))
        (Tree.witness (-119 / 192) true))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (32 / 7) true)))))
            (Tree.witness (-59 / 96) true))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-119 / 192) true)))
        (Tree.witness (-59 / 96) true))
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
                    (Tree.witness (-59 / 96) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-59 / 96) true))))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (192 / 41) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRLL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-59 / 96) true)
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
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-119 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.witness (-119 / 192) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-119 / 192) true))
          (Tree.witness (-119 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (271 / 512), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (271 / 512), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (271 / 512), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (271 / 512), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (-119 / 192) true)
        (Tree.witness (192 / 41) true)))
    (Tree.witness (-59 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-187 / 512), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-187 / 512), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (71 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (71 / 256), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (155 / 256), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (155 / 256), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (135 / 256), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (135 / 256), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 41) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRR
private def cover5LLRRRRRRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 59) false)
    (Tree.split
      (Tree.witness (-71 / 192) true)
      (Tree.witness (4) true)))

private theorem cover5LLRRRRRRRRRRLRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 cover5LLRRRRRRRRRRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRRRRLRR_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := cover5LLRRRRRRRRRRLRR
private def cover5LRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 5) true)
    (Tree.split
      (Tree.witness (192 / 11) true)
      (Tree.split
        (Tree.witness (16) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 5) false)
            (Tree.witness (96 / 7) true))
          (Tree.witness (192 / 17) true)))))

private theorem cover5LRLLL : Exterior false true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 cover5LRLLLTree (by decide +kernel)

private def cover5LRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 5) true)
          (Tree.split
            (Tree.witness (96 / 49) false)
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.witness (32 / 3) true))))
        (Tree.witness (192 / 17) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 16) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (115 / 192) false)
                (Tree.witness (96 / 49) false))
              (Tree.witness (29 / 48) false))
            (Tree.witness (59 / 96) false)))
        (Tree.witness (64 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.witness (12) true)
          (Tree.split
            (Tree.split
              (Tree.witness (8) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (41 / 64) false)
                    (Tree.split
                      (Tree.witness (32 / 17) false)
                      (Tree.witness (125 / 192) false)))
                  (Tree.witness (61 / 96) false))
                (Tree.witness (32 / 5) true)))
            (Tree.witness (96 / 13) true)))
        (Tree.witness (48 / 5) true))))

private theorem cover5LRLLRL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 cover5LRLLRLTree (by decide +kernel)

private def cover5LRLLRRLLLLTree : Tree :=
  (Tree.witness (96 / 7) true)

private theorem cover5LRLLRRLLLL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover5LRLLRRLLLLTree (by decide +kernel)

private def cover5LRLLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (59 / 96) false)
          (Tree.witness (19 / 32) false))
        (Tree.witness (37 / 64) false))
      (Tree.witness (96 / 49) false))
    (Tree.split
      (Tree.witness (19 / 32) false)
      (Tree.witness (192 / 17) true)))

private theorem cover5LRLLRRLLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover5LRLLRRLLLRLTree (by decide +kernel)

private def cover5LRLLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 89) false)
              (Tree.witness (29 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (119 / 192) false)
                (Tree.witness (192 / 91) false))
              (Tree.witness (-23 / 24) true)))
          (Tree.split
            (Tree.witness (113 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (55 / 96) false)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (113 / 192) false)))
              (Tree.witness (-1) true))))
        (Tree.witness (115 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16) true)
            (Tree.split
              (Tree.witness (192 / 91) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (32 / 3) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (16) true)
                    (Tree.witness (-1) true))
                  (Tree.witness (64 / 5) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 5) true)
                      (Tree.witness (-1) true))
                    (Tree.witness (-5 / 16) true))
                  (Tree.witness (48 / 25) false))
                (Tree.witness (-5 / 16) true)))
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (96 / 49) false)
                    (Tree.witness (-21 / 64) true)))))))
        (Tree.witness (192 / 95) false)))
    (Tree.split
      (Tree.witness (29 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 7) true)
            (Tree.witness (-95 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (12) true)))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true)))
        (Tree.split
          (Tree.witness (12) true)
          (Tree.split
            (Tree.witness (19 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (109 / 192) false)
                (Tree.witness (192 / 23) true))
              (Tree.witness (-1) true)))))))

private theorem cover5LRLLRRLLLRR : Exterior false true false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 cover5LRLLRRLLLRRTree (by decide +kernel)


private theorem cover5LRLLRRLLLR : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover5LRLLRRLLLRL) (hr.symm ▸ cover5LRLLRRLLLRR)


private theorem cover5LRLLRRLLL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5LRLLRRLLLL) (hr.symm ▸ cover5LRLLRRLLLR)

private def cover5LRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 5) true)
    (Tree.split
      (Tree.witness (192 / 19) true)
      (Tree.split
        (Tree.witness (192 / 89) false)
        (Tree.split
          (Tree.witness (103 / 192) false)
          (Tree.witness (64 / 7) true)))))

private theorem cover5LRLLRRLLR : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover5LRLLRRLLRTree (by decide +kernel)


private theorem cover5LRLLRRLL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5LRLLRRLLL) (hr.symm ▸ cover5LRLLRRLLR)

private def cover5LRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 5) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (96 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (48 / 5) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (64 / 33) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-1) true))))
              (Tree.witness (64 / 7) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 25) true))))))
    (Tree.witness (8) true))

private theorem cover5LRLLRRLR : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover5LRLLRRLRTree (by decide +kernel)


private theorem cover5LRLLRRL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5LRLLRRLL) (hr.symm ▸ cover5LRLLRRLR)

private def cover5LRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (21 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 48) false)
              (Tree.witness (192 / 17) true))
            (Tree.witness (41 / 64) false)))
        (Tree.witness (59 / 96) false))
      (Tree.split
        (Tree.witness (48 / 5) true)
        (Tree.witness (107 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (8) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 25) true)
            (Tree.witness (61 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (8) true)
                  (Tree.witness (-32 / 31) true))
                (Tree.witness (192 / 25) true))
              (Tree.witness (96 / 17) true))
            (Tree.split
              (Tree.witness (5 / 8) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-64 / 61) true)))
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (192 / 25) true)))

private theorem cover5LRLLRRR : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover5LRLLRRRTree (by decide +kernel)


private theorem cover5LRLLRR : Exterior false true false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5LRLLRRL) (hr.symm ▸ cover5LRLLRRR)


private theorem cover5LRLLR : Exterior false true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5LRLLRL) (hr.symm ▸ cover5LRLLRR)


private theorem cover5LRLL : Exterior false true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5LRLLL) (hr.symm ▸ cover5LRLLR)

private def cover5LRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32) true)
            (Tree.split
              (Tree.witness (48) true)
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (192 / 11) true))))
          (Tree.witness (64 / 5) true)))
      (Tree.split
        (Tree.witness (192 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 7) true)
                  (Tree.witness (64 / 45) false))
                (Tree.witness (8 / 5) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 11) true)
                  (Tree.witness (192 / 133) false))
                (Tree.witness (48 / 31) false))))
          (Tree.witness (32 / 3) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64) true)
                  (Tree.witness (-7 / 192) true))
                (Tree.witness (96 / 5) true)))
            (Tree.split
              (Tree.witness (192 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48) true)
                  (Tree.witness (-1 / 32) true))
                (Tree.witness (16) true))))
          (Tree.witness (96 / 7) true))
        (Tree.split
          (Tree.witness (-7 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.witness (12) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.witness (-7 / 96) true))
                (Tree.split
                  (Tree.witness (12) true)
                  (Tree.witness (-17 / 192) true))))
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.split
                  (Tree.witness (12) true)
                  (Tree.witness (-17 / 192) true)))))))
      (Tree.split
        (Tree.witness (192 / 25) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 2) false)
              (Tree.split
                (Tree.witness (-3 / 64) true)
                (Tree.witness (47 / 48) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.witness (-1 / 24) true))
                (Tree.witness (96 / 65) false))
              (Tree.split
                (Tree.witness (-1 / 24) true)
                (Tree.witness (192 / 143) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.witness (64 / 9) true)))
            (Tree.witness (192 / 23) true))))))

private theorem cover5LRLRLL : Exterior false true false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover5LRLRLLTree (by decide +kernel)

private def cover5LRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 7) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (12) true))
      (Tree.witness (-133 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 19) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (32 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.witness (-125 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 19) true)
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.witness (-67 / 96) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.witness (192 / 19) true))
                (Tree.witness (192 / 137) false))))
          (Tree.witness (-11 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.split
                  (Tree.witness (-11 / 16) true)
                  (Tree.witness (48 / 5) true))))
            (Tree.witness (48 / 5) true))
          (Tree.witness (-139 / 192) true)))))

private theorem cover5LRLRLRL : Exterior false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover5LRLRLRLTree (by decide +kernel)

private def cover5LRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 5) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.split
                (Tree.witness (-1 / 192) true)
                (Tree.split
                  (Tree.witness (-1 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 96) true)
                  (Tree.split
                    (Tree.witness (32 / 3) true)
                    (Tree.witness (-1 / 192) true)))
                (Tree.witness (96 / 7) true)))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.witness (-64 / 17) false)
              (Tree.witness (-31 / 48) true)))))
      (Tree.split
        (Tree.witness (12) true)
        (Tree.split
          (Tree.witness (32 / 3) true)
          (Tree.split
            (Tree.witness (-23 / 32) true)
            (Tree.witness (48 / 5) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 48) true)
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-17 / 24) true))
              (Tree.witness (-1 / 32) true)))
          (Tree.witness (-7 / 192) true))
        (Tree.witness (-17 / 24) true))
      (Tree.witness (-23 / 32) true)))

private theorem cover5LRLRLRRL : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover5LRLRLRRLTree (by decide +kernel)

private def cover5LRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 13) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 13) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-64 / 17) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 9) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-64 / 17) false))
                  (Tree.witness (-96 / 25) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (32 / 3) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-192 / 47) false))))
    (Tree.witness (96 / 11) true))

private theorem cover5LRLRLRRRL : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover5LRLRLRRRLTree (by decide +kernel)

private def cover5LRLRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 157) false)
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.witness (192 / 19) true)
                  (Tree.witness (4 / 3) false)))))
          (Tree.witness (192 / 17) true))
        (Tree.split
          (Tree.witness (32 / 25) false)
          (Tree.split
            (Tree.witness (-1 / 24) true)
            (Tree.witness (-17 / 24) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 47) false)
          (Tree.witness (192 / 23) true))
        (Tree.witness (192 / 145) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 192) true)
                (Tree.split
                  (Tree.witness (8) true)
                  (Tree.witness (-1 / 48) true)))
              (Tree.witness (-1 / 48) true)))
          (Tree.split
            (Tree.witness (-7 / 192) true)
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.split
                (Tree.witness (-5 / 96) true)
                (Tree.witness (192 / 23) true)))))
        (Tree.witness (-1 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 25) false)
          (Tree.witness (192 / 29) true))
        (Tree.witness (192 / 155) false))))

private theorem cover5LRLRLRRRRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover5LRLRLRRRRLLTree (by decide +kernel)

private def cover5LRLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-131 / 192) true)
      (Tree.split
        (Tree.witness (-21 / 32) true)
        (Tree.split
          (Tree.witness (25 / 96) false)
          (Tree.witness (-17 / 24) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 64) false)
          (Tree.witness (-43 / 64) true))
        (Tree.witness (7 / 24) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 64) false)
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (53 / 192) false))
                (Tree.witness (48 / 37) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 23) false)
                  (Tree.witness (53 / 192) false))
                (Tree.witness (64 / 51) false)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-96 / 23) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 23) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 7) true)
                      (Tree.witness (-133 / 192) true))
                    (Tree.witness (-11 / 16) true)))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (64 / 51) false)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-11 / 16) true)))
        (Tree.split
          (Tree.witness (13 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (24 / 19) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 64) false)
                    (Tree.witness (-45 / 64) true))
                  (Tree.witness (25 / 96) false))
                (Tree.witness (16 / 13) false)))
            (Tree.witness (-17 / 24) true))))))

private theorem cover5LRLRLRRRRLR : Exterior false true false (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover5LRLRLRRRRLRTree (by decide +kernel)


private theorem cover5LRLRLRRRRL : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LRLRLRRRRLL) (hr.symm ▸ cover5LRLRLRRRRLR)

private def cover5LRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 9) true)
    (Tree.split
      (Tree.witness (-139 / 192) true)
      (Tree.split
        (Tree.witness (-47 / 64) true)
        (Tree.split
          (Tree.witness (48 / 7) true)
          (Tree.witness (-17 / 24) true)))))

private theorem cover5LRLRLRRRRR : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 cover5LRLRLRRRRRTree (by decide +kernel)


private theorem cover5LRLRLRRRR : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LRLRLRRRRL) (hr.symm ▸ cover5LRLRLRRRRR)


private theorem cover5LRLRLRRR : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LRLRLRRRL) (hr.symm ▸ cover5LRLRLRRRR)


private theorem cover5LRLRLRR : Exterior false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LRLRLRRL) (hr.symm ▸ cover5LRLRLRRR)


private theorem cover5LRLRLR : Exterior false true false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5LRLRLRL) (hr.symm ▸ cover5LRLRLRR)


private theorem cover5LRLRL : Exterior false true false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover5LRLRLL) (hr.symm ▸ cover5LRLRLR)

private def cover5LRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 31) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.split
                (Tree.witness (192 / 97) false)
                (Tree.witness (64 / 9) true)))
            (Tree.witness (48 / 25) false)))
        (Tree.witness (16 / 9) false))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.witness (-161 / 192) true)
                  (Tree.witness (48 / 7) true)))
              (Tree.witness (192 / 31) true))
            (Tree.witness (64 / 37) false)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 29) true)
            (Tree.witness (48 / 25) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-161 / 192) true)
                  (Tree.witness (192 / 31) true))
                (Tree.witness (-27 / 32) true))
              (Tree.witness (-163 / 192) true))
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.split
                (Tree.witness (24 / 13) false)
                (Tree.witness (-59 / 64) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (6) true)
            (Tree.witness (16 / 9) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-163 / 192) true)
            (Tree.witness (48 / 11) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LRLRR : Exterior false true false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 cover5LRLRRTree (by decide +kernel)


private theorem cover5LRLR : Exterior false true false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5LRLRL) (hr.symm ▸ cover5LRLRR)


private theorem cover5LRL : Exterior false true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover5LRLL) (hr.symm ▸ cover5LRLR)

public theorem cover5LRL_checked : Exterior false true false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover5LRL

end CFM.Six.PhaseCover
