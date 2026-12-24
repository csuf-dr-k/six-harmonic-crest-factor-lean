module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (192) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 96) false)
                (Tree.split
                  (Tree.witness (-192) true)
                  (Tree.witness (-187 / 192) false)))
              (Tree.split
                (Tree.witness (-12 / 7) true)
                (Tree.split
                  (Tree.witness (-192) true)
                  (Tree.witness (-31 / 32) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 107) true)
                (Tree.witness (192 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (48) true)
                  (Tree.witness (-59 / 192) true))
                (Tree.witness (192 / 7) true)))))
        (Tree.split
          (Tree.witness (-67 / 192) true)
          (Tree.witness (-185 / 192) false)))
      (Tree.split
        (Tree.witness (64) true)
        (Tree.witness (-23 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48) true)
                  (Tree.witness (-23 / 24) false))
                (Tree.witness (-73 / 192) true))
              (Tree.witness (-19 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (24) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (-73 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.witness (32) true)))
        (Tree.witness (-77 / 192) true))))

private theorem cover5LLRLLLLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover5LLRLLLLLLLTree (by decide +kernel)

private def cover5LLRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 32) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (32) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 13) true))))
              (Tree.witness (-1 / 4) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-31 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (24) true)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.witness (64 / 3) true)
                  (Tree.witness (-73 / 192) true)))
              (Tree.witness (-3 / 8) true))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (96 / 5) true)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-71 / 192) true))))

private theorem cover5LLRLLLLLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover5LLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRLLLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRLLLLLLL) (hr.symm ▸ cover5LLRLLLLLLR)

private def cover5LLRLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-63 / 64) false)
          (Tree.split
            (Tree.witness (-64 / 37) true)
            (Tree.split
              (Tree.witness (-12 / 7) true)
              (Tree.split
                (Tree.witness (32) true)
                (Tree.witness (-1) false)))))
        (Tree.witness (-1) false))
      (Tree.witness (-1) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-187 / 192) false)
              (Tree.witness (48) true))
            (Tree.split
              (Tree.witness (-23 / 24) false)
              (Tree.witness (48) true)))
          (Tree.witness (64 / 3) true))
        (Tree.split
          (Tree.witness (-1) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) false)
              (Tree.split
                (Tree.witness (24) true)
                (Tree.witness (-1) false)))
            (Tree.split
              (Tree.witness (-24 / 13) true)
              (Tree.split
                (Tree.witness (24) true)
                (Tree.witness (-1) false))))))
      (Tree.witness (-1) false)))

private theorem cover5LLRLLLLLRLL : Exterior false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover5LLRLLLLLRLLTree (by decide +kernel)

private def cover5LLRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 24) false)
            (Tree.split
              (Tree.witness (-64 / 37) true)
              (Tree.witness (-7 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 107) true)
              (Tree.split
                (Tree.witness (192 / 7) true)
                (Tree.witness (-187 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 5) true)
                  (Tree.witness (-192 / 107) true))
                (Tree.witness (-16 / 9) true))
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.witness (-77 / 192) true)))))
        (Tree.split
          (Tree.witness (-1) false)
          (Tree.split
            (Tree.witness (-63 / 64) false)
            (Tree.split
              (Tree.witness (-96 / 53) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-95 / 96) false)
                    (Tree.witness (192 / 13) true))
                  (Tree.witness (-32 / 17) true))
                (Tree.witness (-1) false))))))
      (Tree.witness (-1) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48) true)
                (Tree.witness (-1) false))
              (Tree.witness (-85 / 192) true))
            (Tree.witness (-29 / 64) true))
          (Tree.split
            (Tree.witness (96 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32) true)
                (Tree.witness (-7 / 16) true))
              (Tree.witness (192 / 7) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-191 / 192) false)
            (Tree.witness (-31 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (24) true)
                  (Tree.witness (-1) false))
                (Tree.witness (-1) false))
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.witness (-1) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 3) true)
                  (Tree.split
                    (Tree.witness (-1) false)
                    (Tree.witness (64 / 5) true)))
                (Tree.witness (-1) false))
              (Tree.split
                (Tree.witness (96 / 5) true)
                (Tree.witness (-47 / 96) true))))))
      (Tree.split
        (Tree.witness (-43 / 96) true)
        (Tree.witness (-1) false))))

private theorem cover5LLRLLLLLRLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 cover5LLRLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRLLLLLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRLLLLLRLL) (hr.symm ▸ cover5LLRLLLLLRLR)

private def cover5LLRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 35) true)
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.witness (-64 / 35) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (16) true)
                (Tree.witness (-96 / 53) true))
              (Tree.split
                (Tree.witness (64 / 3) true)
                (Tree.split
                  (Tree.witness (16) true)
                  (Tree.witness (-24 / 13) true)))))
          (Tree.split
            (Tree.witness (192 / 77) false)
            (Tree.witness (-15 / 64) true)))
        (Tree.split
          (Tree.witness (-32 / 17) true)
          (Tree.split
            (Tree.witness (-64 / 31) true)
            (Tree.split
              (Tree.witness (-96 / 47) true)
              (Tree.witness (64 / 29) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 13) true)
          (Tree.split
            (Tree.witness (-192 / 95) true)
            (Tree.split
              (Tree.witness (-2) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-31 / 96) true)))))
        (Tree.witness (-48 / 25) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (12) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 101) true)
              (Tree.witness (96 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (16) true)
                (Tree.witness (-32 / 17) true))
              (Tree.witness (96 / 7) true)))
          (Tree.witness (64 / 7) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 17) true)
              (Tree.split
                (Tree.witness (16) true)
                (Tree.witness (-192 / 95) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (-1) false))
                (Tree.witness (-1) false))
              (Tree.split
                (Tree.witness (16) true)
                (Tree.witness (-37 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 77) false)
                (Tree.witness (-192 / 91) true))
              (Tree.witness (12 / 5) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (16 / 7) false))
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (-71 / 192) true)))))
        (Tree.split
          (Tree.witness (-1) false)
          (Tree.split
            (Tree.witness (-64 / 31) true)
            (Tree.split
              (Tree.witness (-192 / 95) true)
              (Tree.split
                (Tree.witness (96 / 11) true)
                (Tree.witness (-48 / 23) true))))))))

private theorem cover5LLRLLLLLRRL : Exterior false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover5LLRLLLLLRRLTree (by decide +kernel)

private def cover5LLRLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16) true)
              (Tree.witness (-48 / 25) true))
            (Tree.witness (64 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 13) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 101) true)))
            (Tree.split
              (Tree.witness (192 / 11) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 103) true)
                    (Tree.witness (-35 / 96) true))
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 103) true)
            (Tree.split
              (Tree.witness (12) true)
              (Tree.witness (-192 / 103) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 13) true)
                  (Tree.witness (64 / 5) true))
                (Tree.witness (-192 / 101) true))
              (Tree.witness (-24 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 13) true)
                (Tree.split
                  (Tree.witness (-96 / 49) true)
                  (Tree.witness (12) true)))
              (Tree.witness (-64 / 33) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.witness (-192 / 97) true))
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.witness (-192 / 95) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 192) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-2) true)))
            (Tree.split
              (Tree.witness (192 / 19) true)
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.witness (-192 / 97) true)
                  (Tree.witness (-49 / 192) true))))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 35) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-73 / 192) true)
                (Tree.witness (-1) false))
              (Tree.witness (-1) false)))
          (Tree.witness (-71 / 192) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-32 / 15) true)))

private theorem cover5LLRLLLLLRRRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover5LLRLLLLLRRRLTree (by decide +kernel)

private def cover5LLRLLLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (12) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 13) true)
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.witness (-48 / 25) true)))
            (Tree.witness (96 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 13) true)
              (Tree.split
                (Tree.witness (64 / 5) true)
                (Tree.split
                  (Tree.witness (-1) false)
                  (Tree.witness (48 / 5) true))))
            (Tree.witness (64 / 5) true)))
        (Tree.witness (48 / 5) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.split
                  (Tree.witness (-1) false)
                  (Tree.witness (-17 / 48) true)))
              (Tree.witness (-27 / 64) true))
            (Tree.witness (-3 / 8) true))
          (Tree.witness (-5 / 12) true))
        (Tree.witness (-23 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 47) false)
          (Tree.split
            (Tree.witness (-48 / 47) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) false)
                  (Tree.witness (12) true))
                (Tree.witness (-64 / 63) false))
              (Tree.witness (-1) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-2) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 95) true))
              (Tree.witness (-96 / 47) true))
            (Tree.split
              (Tree.witness (64 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 31) false)
                  (Tree.witness (-71 / 192) true))
                (Tree.witness (-48 / 23) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 31) true)
                    (Tree.witness (-73 / 192) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-24 / 11) true))
              (Tree.split
                (Tree.witness (-13 / 32) true)
                (Tree.witness (-96 / 47) true)))
            (Tree.split
              (Tree.witness (64 / 7) true)
              (Tree.split
                (Tree.witness (-41 / 96) true)
                (Tree.split
                  (Tree.witness (-48 / 47) false)
                  (Tree.split
                    (Tree.witness (-192 / 89) true)
                    (Tree.witness (-77 / 192) true))))))))))

private theorem cover5LLRLLLLLRRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover5LLRLLLLLRRRRTree (by decide +kernel)


private theorem cover5LLRLLLLLRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1), (-3 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRLLLLLRRRL) (hr.symm ▸ cover5LLRLLLLLRRRR)


private theorem cover5LLRLLLLLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRLLLLLRRL) (hr.symm ▸ cover5LLRLLLLLRRR)


private theorem cover5LLRLLLLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRLLLLLRL) (hr.symm ▸ cover5LLRLLLLLRR)


private theorem cover5LLRLLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRLLLLLL) (hr.symm ▸ cover5LLRLLLLLR)

private def cover5LLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-73 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.witness (51 / 64) false))
          (Tree.witness (-23 / 64) true))
        (Tree.witness (-73 / 192) true)))
    (Tree.split
      (Tree.witness (-1) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 31) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-25 / 64) true)
                        (Tree.witness (-64 / 31) true))
                      (Tree.witness (-73 / 192) true)))
                  (Tree.witness (-25 / 64) true)))
              (Tree.witness (-24 / 23) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.split
                  (Tree.witness (-16 / 7) true)
                  (Tree.witness (-41 / 96) true)))
              (Tree.witness (-1) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.witness (-192 / 95) true))
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (-1) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.split
                (Tree.witness (-1) false)
                (Tree.split
                  (Tree.witness (-192 / 89) true)
                  (Tree.split
                    (Tree.witness (-192 / 91) true)
                    (Tree.witness (-7 / 16) true)))))
            (Tree.split
              (Tree.witness (-85 / 192) true)
              (Tree.witness (-192 / 187) false)))))))

private theorem cover5LLRLLLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover5LLRLLLLRTree (by decide +kernel)


private theorem cover5LLRLLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRLLLLL) (hr.symm ▸ cover5LLRLLLLR)

private def cover5LLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192) true)
          (Tree.witness (-13 / 32) true))
        (Tree.witness (192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (64) true))
                (Tree.witness (-11 / 32) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (64 / 5) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 13) true))))))
        (Tree.witness (192 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.witness (16) true)
          (Tree.witness (-11 / 32) true))
        (Tree.witness (192 / 13) true))))

private theorem cover5LLRLLLRLL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover5LLRLLLRLLTree (by decide +kernel)

private def cover5LLRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.witness (-1) false))
                (Tree.witness (192 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.witness (-1) false))
                (Tree.witness (-31 / 64) true)))
            (Tree.witness (96 / 5) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-47 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 5) true)
                  (Tree.witness (-1) false))
                (Tree.witness (192 / 5) true))
              (Tree.witness (-29 / 64) true)))
          (Tree.witness (-1) false)))
      (Tree.split
        (Tree.witness (48) true)
        (Tree.split
          (Tree.witness (64) true)
          (Tree.split
            (Tree.witness (-35 / 64) true)
            (Tree.witness (16) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48) true)
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (16) true)))
        (Tree.witness (-23 / 48) true))
      (Tree.split
        (Tree.witness (32) true)
        (Tree.witness (-47 / 96) true))))

private theorem cover5LLRLLLRLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover5LLRLLLRLRLTree (by decide +kernel)

private def cover5LLRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 13) true)
            (Tree.split
              (Tree.witness (12 / 5) false)
              (Tree.witness (192 / 19) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 97) true)
                (Tree.split
                  (Tree.witness (192 / 11) true)
                  (Tree.split
                    (Tree.witness (192 / 11) true)
                    (Tree.witness (-1) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 7) true)
                  (Tree.witness (-1) false))
                (Tree.witness (64 / 5) true)))
            (Tree.split
              (Tree.witness (192 / 85) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 3) true)
                  (Tree.split
                    (Tree.witness (192 / 19) true)
                    (Tree.witness (-32 / 15) true)))
                (Tree.witness (32 / 3) true))))))
      (Tree.witness (64 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 7) true)
            (Tree.witness (192 / 19) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 7) true)
                  (Tree.witness (-1) false))
                (Tree.witness (64 / 5) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (12) true)
                  (Tree.witness (-33 / 64) true))
                (Tree.witness (-47 / 96) true)))
            (Tree.witness (96 / 11) true))))
      (Tree.witness (64 / 5) true)))

private theorem cover5LLRLLLRLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 cover5LLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRLLLRLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRLLLRLRL) (hr.symm ▸ cover5LLRLLLRLRR)


private theorem cover5LLRLLLRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRLLLRLL) (hr.symm ▸ cover5LLRLLLRLR)

private def cover5LLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 12) true)
        (Tree.witness (89 / 96) false))
      (Tree.witness (-43 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (79 / 96) false)
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.witness (-3 / 8) true)))
          (Tree.witness (157 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (155 / 192) false)
            (Tree.split
              (Tree.witness (32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 13) true)
                    (Tree.witness (151 / 192) false))
                  (Tree.witness (77 / 96) false))
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (19 / 24) false)))))
          (Tree.witness (51 / 64) false)))
      (Tree.split
        (Tree.witness (-19 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (51 / 64) false)
            (Tree.split
              (Tree.witness (64 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.witness (151 / 192) false))
                (Tree.witness (-13 / 32) true))))
          (Tree.witness (151 / 192) false)))))

private theorem cover5LLRLLLRRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover5LLRLLLRRLTree (by decide +kernel)

private def cover5LLRLLLRRRLTree : Tree :=
  (Tree.witness (-1 / 2) true)

private theorem cover5LLRLLLRRRL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover5LLRLLLRRRLTree (by decide +kernel)

private def cover5LLRLLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-41 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-25 / 64) true)
                (Tree.witness (96 / 41) false))
              (Tree.witness (-79 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 13) true)
                  (Tree.witness (192 / 79) false))
                (Tree.witness (32 / 3) true))
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (64 / 27) false)))))
          (Tree.witness (-79 / 192) true)))
      (Tree.split
        (Tree.witness (-1) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 23) true)
            (Tree.split
              (Tree.witness (192 / 89) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 63) false)
                  (Tree.witness (192 / 83) false))
                (Tree.witness (-64 / 61) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 191) false)
                  (Tree.witness (96 / 43) false))
                (Tree.witness (-24 / 23) false))
              (Tree.witness (-24 / 23) false))
            (Tree.split
              (Tree.witness (96 / 11) true)
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (-96 / 91) false)))))))
    (Tree.split
      (Tree.witness (-41 / 96) true)
      (Tree.witness (-192 / 179) false)))

private theorem cover5LLRLLLRRRRLL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover5LLRLLLRRRRLLTree (by decide +kernel)

private def cover5LLRLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (12) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (96 / 7) true))
          (Tree.witness (-17 / 32) true))
        (Tree.witness (64 / 7) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-95 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (51 / 64) false)
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.split
                    (Tree.witness (192 / 83) false)
                    (Tree.witness (-7 / 16) true))))
              (Tree.split
                (Tree.witness (49 / 64) false)
                (Tree.split
                  (Tree.witness (-33 / 64) true)
                  (Tree.split
                    (Tree.witness (16 / 7) false)
                    (Tree.witness (-91 / 192) true)))))
            (Tree.witness (192 / 17) true))
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.witness (12) true))))
      (Tree.split
        (Tree.witness (-109 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-101 / 192) true)
                  (Tree.witness (24 / 11) false))
                (Tree.witness (-12 / 11) false))
              (Tree.witness (-47 / 96) true))
            (Tree.split
              (Tree.witness (192 / 19) true)
              (Tree.split
                (Tree.witness (192 / 19) true)
                (Tree.witness (-103 / 192) true))))
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.witness (64 / 7) true))))))

private theorem cover5LLRLLLRRRRLR : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover5LLRLLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRLLLRRRRL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRLLLRRRRLL) (hr.symm ▸ cover5LLRLLLRRRRLR)

private def cover5LLRLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 16) true)
        (Tree.split
          (Tree.witness (-25 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 192) true)
                  (Tree.witness (-96 / 91) false))
                (Tree.witness (-91 / 192) true))
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.witness (-47 / 96) true)))
            (Tree.witness (-23 / 48) true))))
      (Tree.witness (-15 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.witness (12) true)
        (Tree.split
          (Tree.witness (-53 / 96) true)
          (Tree.witness (48 / 5) true)))
      (Tree.witness (-29 / 64) true)))

private theorem cover5LLRLLLRRRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover5LLRLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRLLLRRRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRLLLRRRRL) (hr.symm ▸ cover5LLRLLLRRRRR)


private theorem cover5LLRLLLRRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRLLLRRRL) (hr.symm ▸ cover5LLRLLLRRRR)


private theorem cover5LLRLLLRR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRLLLRRL) (hr.symm ▸ cover5LLRLLLRRR)


private theorem cover5LLRLLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRLLLRL) (hr.symm ▸ cover5LLRLLLRR)


private theorem cover5LLRLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRLLLL) (hr.symm ▸ cover5LLRLLLR)

public theorem cover5LLRLLL_checked : Exterior false true false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover5LLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLLTree : Tree :=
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
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (65 / 256), (131 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRRLRLRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (5 / 32) false)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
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
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (192 / 41) true)))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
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
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false)))))
              (Tree.witness (-1638027 / 6250000) true)))))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (297 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (297 / 512), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (37 / 64), (149 / 256), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (192 / 41) true))))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.witness (5 / 32) false)))
        (Tree.witness (192 / 41) true)))
    (Tree.witness (192 / 41) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLLRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (192 / 41) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (192 / 41) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (192 / 41) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRLLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (-39 / 64) true)))
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))))))
            (Tree.witness (192 / 41) true)))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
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
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (-39 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRRTree : Tree :=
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
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRLTree : Tree :=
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
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (192 / 41) true)
                            (Tree.witness (-39 / 64) true))
                          (Tree.witness (-39 / 64) true))))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (192 / 41) true)))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (-39 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (135 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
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
          (Tree.witness (192 / 41) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLLL : Exterior false true false (⟨(-91 / 512), (-363 / 2048), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-363 / 2048), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLLR : Exterior false true false (⟨(-363 / 2048), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-363 / 2048), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) 0 = (⟨(-91 / 512), (-363 / 2048), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) 0 = (⟨(-363 / 2048), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (192 / 41) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (271 / 1024), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (271 / 1024), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (271 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (271 / 1024), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLRTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-192 / 149) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (192 / 41) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.witness (192 / 41) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false))
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-192 / 149) false))))))))
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (5 / 32) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (192 / 41) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-39 / 64) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true))))
            (Tree.witness (5 / 32) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (603 / 1024), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (603 / 1024), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (603 / 1024), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-39 / 64) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-39 / 64) true))))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.witness (-39 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 149) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-39 / 64) true))))
            (Tree.witness (-192 / 149) false))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-192 / 149) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-39 / 64) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-192 / 149) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-39 / 64) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-39 / 64) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (603 / 1024), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (603 / 1024), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (603 / 1024), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true))))
            (Tree.witness (192 / 41) true)))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-39 / 64) true)
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-192 / 149) false))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-39 / 64) true)))
                  (Tree.witness (192 / 41) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-39 / 64) true))
                      (Tree.witness (-39 / 64) true))))))
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true)))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-39 / 64) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true)))))))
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
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (5 / 32) false))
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
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-39 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-39 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true)))))))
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
            (Tree.witness (5 / 32) false))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (603 / 1024), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (603 / 1024), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 3 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (603 / 1024), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 3 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (603 / 1024), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (265 / 512), (531 / 1024), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (531 / 1024), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-39 / 64) true)
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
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
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true)))))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-39 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-387 / 1024), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-387 / 1024), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRRTree : Tree :=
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
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRR_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLRLLRR

end CFM.Six.PhaseCover
