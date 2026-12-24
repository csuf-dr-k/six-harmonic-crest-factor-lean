module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLLLLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-43 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 31) true)
          (Tree.split
            (Tree.witness (16 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 65) true)
                (Tree.witness (-179 / 192) true))
              (Tree.witness (3) true))))
        (Tree.witness (16 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 61) true)
            (Tree.split
              (Tree.witness (-23 / 24) true)
              (Tree.witness (32 / 11) true)))
          (Tree.witness (-85 / 96) true))
        (Tree.witness (-89 / 96) true))))

private theorem cover2RRLLLLLLRLLRLL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLRLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 16) true)
            (Tree.witness (1 / 48) false))
          (Tree.witness (-91 / 96) true))
        (Tree.witness (-63 / 64) true))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 19) false)
                (Tree.witness (-181 / 192) true))
              (Tree.witness (192 / 149) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.witness (192 / 167) false))
                (Tree.witness (1 / 96) false))
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.split
                  (Tree.witness (-37 / 96) true)
                  (Tree.witness (64 / 53) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 79) false)
                    (Tree.split
                      (Tree.witness (-59 / 64) true)
                      (Tree.split
                        (Tree.witness (-61 / 64) true)
                        (Tree.witness (16 / 13) false))))
                  (Tree.witness (-181 / 192) true))
                (Tree.witness (-23 / 24) true))
              (Tree.witness (96 / 79) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-61 / 64) true)
                        (Tree.witness (-17 / 48) true))
                      (Tree.witness (-71 / 192) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-23 / 24) true)
                      (Tree.witness (-17 / 48) true))
                    (Tree.witness (-31 / 32) true)))
                (Tree.witness (-187 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (192 / 161) false))
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.witness (96 / 83) false)
                    (Tree.split
                      (Tree.witness (-31 / 32) true)
                      (Tree.witness (-17 / 48) true))))))))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 31) true)
            (Tree.split
              (Tree.witness (-95 / 96) true)
              (Tree.witness (192 / 157) false)))
          (Tree.split
            (Tree.witness (48 / 17) true)
            (Tree.split
              (Tree.witness (-191 / 192) true)
              (Tree.witness (192 / 167) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-63 / 64) true)
              (Tree.split
                (Tree.witness (96 / 77) false)
                (Tree.witness (-63 / 64) true)))
            (Tree.witness (1 / 192) false))
          (Tree.split
            (Tree.witness (-91 / 96) true)
            (Tree.witness (-187 / 192) true)))
        (Tree.witness (-1) true))))

private theorem cover2RRLLLLLLRLLRLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRLLRLL) (hr.symm ▸ cover2RRLLLLLLRLLRLR)

private def cover2RRLLLLLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-89 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 11) true)
            (Tree.split
              (Tree.witness (-11 / 12) true)
              (Tree.split
                (Tree.witness (32 / 25) false)
                (Tree.witness (-173 / 192) true))))
          (Tree.witness (-169 / 192) true))
        (Tree.witness (-169 / 192) true))
      (Tree.witness (-11 / 12) true)))

private theorem cover2RRLLLLLLRLLRRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover2RRLLLLLLRLLRRLTree (by decide +kernel)

private def cover2RRLLLLLLRLLRRRLTree : Tree :=
  (Tree.witness (-185 / 192) true)

private theorem cover2RRLLLLLLRLLRRRL : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) 0 cover2RRLLLLLLRLLRRRLTree (by decide +kernel)

private def cover2RRLLLLLLRLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-15 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 155) false)
              (Tree.split
                (Tree.witness (192 / 155) false)
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.witness (192 / 155) false))))
            (Tree.witness (96 / 79) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 64) true)
                (Tree.split
                  (Tree.witness (-185 / 192) true)
                  (Tree.witness (16 / 13) false)))
              (Tree.witness (-181 / 192) true))
            (Tree.witness (-23 / 24) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-179 / 192) true)
                (Tree.witness (-23 / 64) true))
              (Tree.witness (-91 / 96) true))
            (Tree.witness (-47 / 48) true))
          (Tree.witness (-63 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 83) false)
                (Tree.witness (-25 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-24 / 13) false)
                    (Tree.witness (-23 / 24) true))
                  (Tree.witness (192 / 163) false))
                (Tree.witness (-73 / 192) true)))
            (Tree.split
              (Tree.witness (8 / 7) false)
              (Tree.split
                (Tree.witness (8 / 7) false)
                (Tree.split
                  (Tree.witness (-31 / 32) true)
                  (Tree.witness (96 / 83) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 32) true)
                  (Tree.split
                    (Tree.witness (-73 / 192) true)
                    (Tree.witness (-31 / 32) true)))
                (Tree.witness (-37 / 96) true))
              (Tree.split
                (Tree.witness (-61 / 64) true)
                (Tree.split
                  (Tree.witness (-63 / 64) true)
                  (Tree.witness (-25 / 64) true))))
            (Tree.witness (-47 / 48) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 107) false)
            (Tree.witness (-91 / 96) true))
          (Tree.witness (-23 / 24) true)))
      (Tree.split
        (Tree.witness (-187 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-185 / 192) true)
                (Tree.witness (-48 / 25) false))
              (Tree.witness (-47 / 48) true)))
          (Tree.witness (-187 / 192) true)))))

private theorem cover2RRLLLLLLRLLRRRRLL : Exterior true false true (⟨(0), (1 / 8), (1 / 4), (3 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (1 / 4), (3 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 2 cover2RRLLLLLLRLLRRRRLLTree (by decide +kernel)

private def cover2RRLLLLLLRLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-181 / 192) true)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (64 / 57) false)
          (Tree.witness (-1) true))))
    (Tree.witness (-187 / 192) true))

private theorem cover2RRLLLLLLRLLRRRRLR : Exterior true false true (⟨(0), (1 / 8), (3 / 8), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 8), (3 / 8), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 2 cover2RRLLLLLLRLLRRRRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLRRRRL : Exterior true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (1 / 4), (3 / 8), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 8), (3 / 8), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRLLRRRRLL) (hr.symm ▸ cover2RRLLLLLLRLLRRRRLR)

private def cover2RRLLLLLLRLLRRRRRTree : Tree :=
  (Tree.witness (-31 / 32) true)

private theorem cover2RRLLLLLLRLLRRRRR : Exterior true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 1 cover2RRLLLLLLRLLRRRRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLLRRRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 8), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLLLRLLRRRRL) (hr.symm ▸ cover2RRLLLLLLRLLRRRRR)


private theorem cover2RRLLLLLLRLLRRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLLLRLLRRRL) (hr.symm ▸ cover2RRLLLLLLRLLRRRR)


private theorem cover2RRLLLLLLRLLRR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 4), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLLLRLLRRL) (hr.symm ▸ cover2RRLLLLLLRLLRRR)


private theorem cover2RRLLLLLLRLLR : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRLLRL) (hr.symm ▸ cover2RRLLLLLLRLLRR)

public theorem cover2RRLLLLLLRLLR_checked : Exterior true false true (⟨(0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := cover2RRLLLLLLRLLR
private def cover5LLRRRRRLLLLLLTree : Tree :=
  (Tree.witness (64 / 11) true)

private theorem cover5LLRRRRRLLLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 9) true)
          (Tree.split
            (Tree.witness (48 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 9) true)
                    (Tree.witness (-64 / 27) true))
                  (Tree.witness (64 / 9) true)))
              (Tree.witness (192 / 31) true))))
        (Tree.witness (64 / 9) true))
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 7) true)
          (Tree.split
            (Tree.witness (-85 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 29) true)
                    (Tree.split
                      (Tree.witness (-91 / 192) true)
                      (Tree.split
                        (Tree.witness (-96 / 85) false)
                        (Tree.witness (6) true))))
                  (Tree.witness (48 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 31) true)
                    (Tree.witness (-95 / 192) true))
                  (Tree.witness (192 / 31) true)))
              (Tree.witness (64 / 11) true))))
        (Tree.witness (48 / 7) true)))
    (Tree.witness (192 / 35) true))

private theorem cover5LLRRRRRLLLLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover5LLRRRRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 29) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.witness (-64 / 27) true))
              (Tree.witness (192 / 31) true))
            (Tree.split
              (Tree.split
                (Tree.witness (6) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 27) false)
                    (Tree.witness (192 / 31) true))
                  (Tree.witness (-32 / 13) true)))
              (Tree.witness (6) true)))
          (Tree.witness (64 / 11) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 83) false)
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.witness (-96 / 85) false)))
            (Tree.split
              (Tree.witness (-64 / 27) true)
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (-192 / 167) false))))
          (Tree.split
            (Tree.witness (192 / 103) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (192 / 31) true))))
        (Tree.split
          (Tree.witness (-32 / 27) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.witness (-50000000 / 18699419) true)))))))
    (Tree.split
      (Tree.witness (192 / 29) true)
      (Tree.split
        (Tree.witness (192 / 29) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 27) false)
              (Tree.witness (32 / 5) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (32 / 5) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLLLLLRRLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 29) true)
          (Tree.split
            (Tree.witness (192 / 29) true)
            (Tree.split
              (Tree.split
                (Tree.witness (6) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 5) true)
                    (Tree.split
                      (Tree.witness (192 / 31) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (64 / 11) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (35 / 192) false)
                              (Tree.witness (-32 / 27) false))
                            (Tree.witness (6) true)))
                        (Tree.witness (6) true))))
                  (Tree.witness (32 / 5) true)))
              (Tree.witness (192 / 31) true))))
        (Tree.witness (192 / 29) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLLLLLRRLRLLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLLLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 17) true)
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (192 / 31) true)))
          (Tree.witness (6) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 27) true)
              (Tree.witness (192 / 31) true))
            (Tree.split
              (Tree.split
                (Tree.witness (6) true)
                (Tree.witness (-192 / 163) false))
              (Tree.witness (6) true)))
          (Tree.witness (6) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 53) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (64 / 11) true))
                  (Tree.witness (35 / 192) false))
                (Tree.witness (-192 / 163) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 31) true)
                  (Tree.witness (3 / 16) false))
                (Tree.witness (-32 / 27) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.witness (64 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (-192 / 79) true))
              (Tree.witness (96 / 17) true))))))
    (Tree.witness (96 / 17) true))

private theorem cover5LLRRRRRLLLLLRRLRLLRLL : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 cover5LLRRRRRLLLLLRRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRRLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (6) true)
    (Tree.split
      (Tree.witness (11 / 64) false)
      (Tree.witness (96 / 17) true)))

private theorem cover5LLRRRRRLLLLLRRLRLLRLRLL : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (1 / 4), (5 / 16), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (1 / 4), (5 / 16), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 3 cover5LLRRRRRLLLLLRRLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRRLRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 31) true)
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (6) true)))
          (Tree.witness (-192 / 79) true))
        (Tree.witness (96 / 17) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.witness (11 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 161) false)
                (Tree.witness (11 / 64) false))
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.witness (-64 / 27) true))
                  (Tree.witness (6) true))))
            (Tree.witness (35 / 192) false)))
        (Tree.split
          (Tree.witness (6) true)
          (Tree.split
            (Tree.witness (6) true)
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.witness (64 / 11) true))))))
    (Tree.split
      (Tree.witness (64 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.witness (6) true)
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.witness (-12 / 5) true))
                  (Tree.witness (64 / 11) true)))
              (Tree.witness (96 / 17) true))))
        (Tree.witness (6) true))))

private theorem cover5LLRRRRRLLLLLRRLRLLRLRLRL : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (3 / 8), (7 / 16), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (3 / 8), (7 / 16), (0), (1 / 8)⟩ : Box) 4 cover5LLRRRRRLLLLLRRLRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRRLRLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 96) false)
          (Tree.witness (-6 / 5) false))
        (Tree.split
          (Tree.witness (17 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.split
                (Tree.witness (-192 / 161) false)
                (Tree.witness (17 / 96) false)))
            (Tree.witness (11 / 64) false))))
      (Tree.witness (1 / 6) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.witness (-11 / 48) true)))
          (Tree.witness (-192 / 77) true))
        (Tree.split
          (Tree.witness (6) true)
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (17 / 96) false))
              (Tree.witness (96 / 17) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.witness (1 / 6) false))
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.witness (-192 / 79) true))
                  (Tree.witness (96 / 17) true))))
            (Tree.witness (17 / 96) false)))
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.split
            (Tree.witness (96 / 17) true)
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (192 / 35) true)))))))

private theorem cover5LLRRRRRLLLLLRRLRLLRLRLRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (7 / 16), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (7 / 16), (1 / 2), (0), (1 / 8)⟩ : Box) 4 cover5LLRRRRRLLLLLRRLRLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLLLRRLRLLRLRLR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 3 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (3 / 8), (7 / 16), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 3 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (7 / 16), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLLRLRLRR)


private theorem cover5LLRRRRRLLLLLRRLRLLRLRL : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 2 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (1 / 4), (5 / 16), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 2 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (5 / 16), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLLRLRLR)

private def cover5LLRRRRRLLLLLRRLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 31) true)
    (Tree.split
      (Tree.witness (192 / 31) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (6) true)
              (Tree.split
                (Tree.witness (6) true)
                (Tree.witness (17 / 96) false)))
            (Tree.witness (6) true))
          (Tree.witness (17 / 96) false))
        (Tree.witness (64 / 11) true))))

private theorem cover5LLRRRRRLLLLLRRLRLLRLRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRRLLLLLRRLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLLLRRLRLLRLR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 = (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLLRLRR)


private theorem cover5LLRRRRRLLLLLRRLRLLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLLRLL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLLRLR)

private def cover5LLRRRRRLLLLLRRLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 17) true)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.witness (96 / 17) true)))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLLLLLRRLRLLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLLLRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLLLRRLRLLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLLRL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLLRR)


private theorem cover5LLRRRRRLLLLLRRLRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLLR)

private def cover5LLRRRRRLLLLLRRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 163) false)
            (Tree.witness (32 / 5) true))
          (Tree.split
            (Tree.witness (-96 / 83) false)
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.split
                (Tree.witness (-64 / 27) true)
                (Tree.witness (192 / 31) true)))))
        (Tree.witness (-64 / 55) false))
      (Tree.split
        (Tree.witness (32 / 5) true)
        (Tree.witness (-6 / 5) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 27) true)
                (Tree.witness (32 / 5) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.witness (-55 / 96) true))
                (Tree.witness (-107 / 192) true)))
            (Tree.witness (64 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 27) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 96) true)
                      (Tree.witness (64 / 11) true))
                    (Tree.witness (-12 / 5) true))
                  (Tree.witness (-64 / 55) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 31) true)
                    (Tree.split
                      (Tree.witness (-115 / 192) true)
                      (Tree.witness (6) true)))
                  (Tree.witness (-113 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-12 / 5) true)
                (Tree.witness (6) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.witness (-12 / 5) true))
                (Tree.witness (64 / 11) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.split
                (Tree.witness (-64 / 27) true)
                (Tree.witness (-35 / 64) true))))
          (Tree.witness (-64 / 53) false)))
      (Tree.split
        (Tree.witness (64 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.witness (6) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-192 / 161) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 11) true)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-19 / 32) true))))))))

private theorem cover5LLRRRRRLLLLLRRLRLRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRLLLLLRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (6) true)
        (Tree.split
          (Tree.witness (96 / 17) true)
          (Tree.witness (-32 / 13) true)))
      (Tree.witness (6) true))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 17) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-12 / 5) true)
                (Tree.witness (6) true))
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.witness (64 / 11) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.split
                (Tree.witness (-12 / 5) true)
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.witness (-192 / 79) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (96 / 17) true)))

private theorem cover5LLRRRRRLLLLLRRLRLRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLLLRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLLLRRLRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLRLR)

private def cover5LLRRRRRLLLLLRRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 79) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 41) false)
          (Tree.witness (6) true))
        (Tree.witness (-16 / 13) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRLLLLLRRLRLRRLL : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 cover5LLRRRRRLLLLLRRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRRLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 41) false)
          (Tree.split
            (Tree.witness (-192 / 161) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.split
                    (Tree.witness (-32 / 27) false)
                    (Tree.split
                      (Tree.witness (-64 / 53) false)
                      (Tree.witness (-37 / 64) true))))
                (Tree.witness (-6 / 5) false))
              (Tree.witness (-48 / 41) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-12 / 5) true)
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.witness (-192 / 161) false)))
          (Tree.split
            (Tree.witness (-32 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 17) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 11) true)
                        (Tree.witness (-64 / 53) false))
                      (Tree.witness (64 / 11) true)))
                  (Tree.witness (64 / 11) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 161) false)
                  (Tree.witness (96 / 17) true))
                (Tree.witness (-192 / 77) true))))))
      (Tree.split
        (Tree.witness (-192 / 161) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-12 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 161) false)
                  (Tree.witness (96 / 17) true))
                (Tree.witness (-192 / 155) false))
              (Tree.witness (-192 / 161) false)))
          (Tree.split
            (Tree.witness (-32 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 79) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (11 / 64) false)
                        (Tree.witness (-6 / 5) false))
                      (Tree.split
                        (Tree.witness (11 / 64) false)
                        (Tree.witness (-64 / 53) false))))
                  (Tree.split
                    (Tree.witness (192 / 35) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 17) true)
                        (Tree.witness (-32 / 13) true))
                      (Tree.witness (96 / 17) true))))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 77) true)
                      (Tree.witness (16 / 3) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (-32 / 13) true))
                      (Tree.split
                        (Tree.witness (11 / 64) false)
                        (Tree.split
                          (Tree.witness (192 / 35) true)
                          (Tree.witness (1 / 6) false)))))))
              (Tree.witness (-96 / 79) false))))))
    (Tree.witness (-32 / 27) false))

private theorem cover5LLRRRRRLLLLLRRLRLRRLRL : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRRLLLLLRRLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRRLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-6 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (6) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (64 / 11) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (192 / 35) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 161) false)
          (Tree.split
            (Tree.witness (-64 / 53) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (1 / 6) false))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.witness (-6 / 5) false))
            (Tree.witness (96 / 17) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 157) false)
                    (Tree.witness (1 / 6) false))
                  (Tree.witness (96 / 17) true)))
              (Tree.witness (-16 / 13) false))
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.witness (-192 / 155) false)))))))
    (Tree.witness (-64 / 53) false))

private theorem cover5LLRRRRRLLLLLRRLRLRRLRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRRLLLLLRRLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLLLRRLRLRRLR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 = (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLRRLRR)


private theorem cover5LLRRRRRLLLLLRRLRLRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLRRLR)

private def cover5LLRRRRRLLLLLRRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 79) true)
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.witness (64 / 11) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-96 / 37) true))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (96 / 17) true)
      (Tree.split
        (Tree.witness (192 / 35) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (192 / 37) true)))))

private theorem cover5LLRRRRRLLLLLRRLRLRRRL : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLLLLLRRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLLLRRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.witness (96 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-192 / 79) true))
              (Tree.witness (192 / 35) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-32 / 13) true)))
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 77) true)
                    (Tree.witness (16 / 3) true))
                  (Tree.witness (-48 / 19) true)))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 13) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.split
      (Tree.witness (16 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (-192 / 161) false))
              (Tree.witness (64 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-192 / 157) false))
              (Tree.witness (96 / 17) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 79) false)
                    (Tree.witness (192 / 35) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-192 / 157) false)
                      (Tree.split
                        (Tree.witness (-192 / 155) false)
                        (Tree.witness (16 / 3) true)))))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRLLLLLRRLRLRRRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLLLLLRRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLLLRRLRLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLRRRR)


private theorem cover5LLRRRRRLLLLLRRLRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLRRR)


private theorem cover5LLRRRRRLLLLLRRLRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLRR)


private theorem cover5LLRRRRRLLLLLRRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRLR)

private def cover5LLRRRRRLLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 5) true)
    (Tree.split
      (Tree.witness (6) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.witness (-32 / 27) false))
            (Tree.witness (6) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 13) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (6) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (64 / 11) true))
                (Tree.witness (-192 / 157) false)))
            (Tree.witness (96 / 17) true)))
        (Tree.witness (192 / 35) true))))

private theorem cover5LLRRRRRLLLLLRRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLLLRRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLRR)


private theorem cover5LLRRRRRLLLLLRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRLLLLLRRLR)

private def cover5LLRRRRRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 35) false)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (12 / 7) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLLLLLRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 cover5LLRRRRRLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRLLLLLRRR)


private theorem cover5LLRRRRRLLLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRLLLLLRR)


private theorem cover5LLRRRRRLLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRLLLLLR)

private def cover5LLRRRRRLLLLRTree : Tree :=
  (Tree.witness (6) true)

private theorem cover5LLRRRRRLLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5LLRRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRLLLLR)

public theorem cover5LLRRRRRLLLL_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRLLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLL_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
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
                (Tree.witness (5 / 32) false)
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
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (-1638027 / 6250000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-39 / 64) true)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (5 / 32) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-39 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLLTree : Tree :=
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
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRLL : Exterior false true false (⟨(-91 / 512), (-363 / 2048), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-363 / 2048), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-39 / 64) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-39 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRLR : Exterior false true false (⟨(-91 / 512), (-363 / 2048), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-363 / 2048), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRL : Exterior false true false (⟨(-91 / 512), (-363 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-363 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-363 / 2048), (-391 / 1024), (-781 / 2048), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-363 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-363 / 2048), (-781 / 2048), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-363 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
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
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-39 / 64) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-39 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRR : Exterior false true false (⟨(-363 / 2048), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-363 / 2048), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-363 / 2048), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 0 = (⟨(-363 / 2048), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (267 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (267 / 1024), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (597 / 1024), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (597 / 1024), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-39 / 64) true))))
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
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLRLTree : Tree :=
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
                      (Tree.witness (5 / 32) false)
                      (Tree.witness (-39 / 64) true)))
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
              (Tree.witness (5 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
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
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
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
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))))
                  (Tree.witness (15679283 / 100000000) false))))))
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
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true))))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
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
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-391 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-391 / 1024), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-39 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLLTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-39 / 64) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))))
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (5 / 32) false))
                        (Tree.split
                          (Tree.witness (-39 / 64) true)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (-39 / 64) true)))))
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-39 / 64) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRRTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-195 / 512), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLR_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRLR
private def cover7LLRLRRRRLRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (192 / 125) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.witness (5 / 48) false))
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (192 / 125) false)))))
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.split
            (Tree.witness (3 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (1 / 12) false)))
              (Tree.witness (17 / 192) false)))))
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 125) false))))
    (Tree.split
      (Tree.witness (7 / 64) false)
      (Tree.witness (-61 / 192) true)))

private theorem cover7LLRLRRRRLRRRLLLRLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLLTree (by decide +kernel)

public theorem cover7LLRLRRRRLRRRLLLRLL_checked : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (1 / 2), (5 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRLLLRLL
private def cover7LLRLRRRRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 21) false)
    (Tree.split
      (Tree.witness (-17 / 48) true)
      (Tree.witness (3 / 2) false)))

private theorem cover7LLRLRRRRLRRRLLR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) 0 cover7LLRLRRRRLRRRLLRTree (by decide +kernel)

public theorem cover7LLRLRRRRLRRRLLR_checked : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := cover7LLRLRRRRLRRRLLR
private def cover7LLRLRRRRLRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover7LLRLRRRRLRRRLRLLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRLRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 2) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (192 / 131) false)))
      (Tree.witness (48 / 31) false))
    (Tree.witness (-1 / 4) true))

private theorem cover7LLRLRRRRLRRRLRLLRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRLRLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 43) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-16 / 11) false)
          (Tree.witness (3 / 2) false))
        (Tree.split
          (Tree.witness (-192 / 131) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (64 / 45) false))

private theorem cover7LLRLRRRRLRRRLRLLRRLLL : Exterior false false false (⟨(-1 / 4), (-3 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-3 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRLRLLRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLRLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 131) false))
            (Tree.witness (17 / 192) false))
          (Tree.witness (96 / 65) false))
        (Tree.witness (19 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 131) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 133) false)
                  (Tree.witness (19 / 192) false))
                (Tree.witness (-192 / 133) false)))
            (Tree.witness (19 / 192) false))
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 192) false)
                    (Tree.witness (-7 / 24) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.split
                    (Tree.witness (3 / 32) false)
                    (Tree.witness (96 / 65) false)))))))
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 45) false))
            (Tree.witness (17 / 192) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 67) false)
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.witness (64 / 43) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 131) false)
                (Tree.witness (-192 / 131) false))
              (Tree.witness (192 / 49) true))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (-37 / 48) true))
              (Tree.witness (-25 / 32) true)))
          (Tree.witness (192 / 131) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.split
                  (Tree.witness (64 / 45) false)
                  (Tree.witness (19 / 192) false))))
            (Tree.witness (3 / 32) false))
          (Tree.split
            (Tree.witness (192 / 131) false)
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 32) false)
                (Tree.split
                  (Tree.witness (96 / 67) false)
                  (Tree.witness (1 / 12) false)))
              (Tree.witness (192 / 133) false)))))))

private theorem cover7LLRLRRRRLRRRLRLLRRLLR : Exterior false false false (⟨(-3 / 16), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 16), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRLRLLRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLRLLRRLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLRLLRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLRLLRRLLR)

private def cover7LLRLRRRRLRRRLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 127) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (64 / 43) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (64 / 43) false)))

private theorem cover7LLRLRRRRLRRRLRLLRRLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 cover7LLRLRRRRLRRRLRLLRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLRLLRRL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLRLLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLRLLRRLR)

private def cover7LLRLRRRRLRRRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 45) false)
                (Tree.split
                  (Tree.witness (3 / 32) false)
                  (Tree.witness (32 / 23) false)))
              (Tree.witness (16 / 11) false))
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (17 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.split
                (Tree.witness (32 / 23) false)
                (Tree.witness (1 / 12) false)))
            (Tree.witness (5 / 64) false)))))
    (Tree.split
      (Tree.witness (-13 / 48) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover7LLRLRRRRLRRRLRLLRRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-5 / 8), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-5 / 8), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRLRLLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLRLLRR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-5 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-5 / 8), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLRLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLRLLRRR)


private theorem cover7LLRLRRRRLRRRLRLLR : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (5 / 8), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (5 / 8), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLRLLRR)


private theorem cover7LLRLRRRRLRRRLRLL : Exterior false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (-1 / 8), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-1 / 8), (-1 / 8), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLRLLR)

private def cover7LLRLRRRRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 12) false)
          (Tree.witness (-5 / 16) true))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.split
            (Tree.witness (96 / 65) false)
            (Tree.witness (17 / 192) false)))
        (Tree.witness (5 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 192) false)
                    (Tree.witness (64 / 17) true))
                  (Tree.witness (5 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-151 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (5 / 48) false)
                          (Tree.split
                            (Tree.witness (-3 / 4) true)
                            (Tree.witness (17 / 192) false)))
                        (Tree.witness (-37 / 48) true))
                      (Tree.witness (-149 / 192) true)))
                  (Tree.witness (17 / 192) false))))
            (Tree.witness (7 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-59 / 192) true)
                        (Tree.witness (96 / 65) false))
                      (Tree.witness (3 / 32) false))
                    (Tree.witness (-29 / 96) true))
                  (Tree.witness (-9 / 32) true)))
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.witness (48 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 11) false)
                      (Tree.witness (1 / 12) false))
                    (Tree.witness (96 / 65) false)))))
            (Tree.split
              (Tree.witness (17 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 13) true)
                  (Tree.witness (7 / 96) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 192) false)
                    (Tree.witness (64 / 45) false))
                  (Tree.witness (5 / 64) false))))))
        (Tree.split
          (Tree.witness (13 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 64) false)
                    (Tree.witness (24 / 17) false))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (1 / 16) false))))))

private theorem cover7LLRLRRRRLRRRLRLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 1 cover7LLRLRRRRLRRRLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLRL : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLRLR)

private def cover7LLRLRRRRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (16 / 11) false))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 21) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (192 / 131) false)))
            (Tree.witness (-1 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (13 / 192) false)
                      (Tree.witness (-21 / 64) true))
                    (Tree.witness (-31 / 96) true)))))
            (Tree.witness (-67 / 192) true))))))

private theorem cover7LLRLRRRRLRRRLRR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) 0 cover7LLRLRRRRLRRRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLR : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLRR)

public theorem cover7LLRLRRRRLRRRLR_checked : Exterior false false false (⟨(-1 / 4), (0), (-1 / 4), (0), (1 / 2), (3 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover7LLRLRRRRLRRRLR

end CFM.Six.PhaseCover
