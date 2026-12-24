module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1LRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (53 / 64) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-131 / 192) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.witness (7 / 8) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (149 / 192) false))
          (Tree.witness (-133 / 192) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (13 / 16) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-11 / 16) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover1LRLRL : Exterior true true false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover1LRLRLTree (by decide +kernel)

public theorem cover1LRLRL_checked : Exterior true true false (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover1LRLRL
private def cover5LLRRLRLLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 47) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 49) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (12) true)
                    (Tree.witness (11 / 48) false))
                  (Tree.witness (-64 / 33) true)))
              (Tree.witness (23 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-2) true)
                (Tree.split
                  (Tree.witness (192 / 17) true)
                  (Tree.witness (-2) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 3) true)
                    (Tree.witness (11 / 48) false))
                  (Tree.witness (-192 / 97) true))
                (Tree.split
                  (Tree.witness (192 / 19) true)
                  (Tree.witness (-192 / 95) true)))))
          (Tree.split
            (Tree.witness (43 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 31) true)
                (Tree.split
                  (Tree.witness (15 / 64) false)
                  (Tree.witness (-96 / 47) true)))
              (Tree.witness (7 / 32) false))))
        (Tree.witness (-192 / 95) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 32) false)
            (Tree.split
              (Tree.witness (-192 / 95) true)
              (Tree.witness (41 / 192) false)))
          (Tree.witness (5 / 24) false))
        (Tree.witness (-192 / 97) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.witness (-2) true))
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 32) false)
                      (Tree.witness (64 / 7) true))
                    (Tree.witness (41 / 192) false))))
              (Tree.witness (13 / 64) false)))
          (Tree.witness (13 / 64) false))
        (Tree.witness (-64 / 31) true))))

private theorem cover5LLRRLRLLLRLLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRLLLRLLLLLTree (by decide +kernel)

private def cover5LLRRLRLLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 192) true)
        (Tree.witness (-35 / 192) true))
      (Tree.witness (-64 / 31) true))
    (Tree.split
      (Tree.split
        (Tree.witness (8) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 15) true)
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.witness (-48 / 23) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 96) true)
                (Tree.witness (-48 / 23) true))
              (Tree.split
                (Tree.witness (96 / 13) true)
                (Tree.witness (-192 / 89) true))))
          (Tree.witness (-41 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 47) true)
          (Tree.witness (-5 / 24) true))
        (Tree.witness (-32 / 15) true))))

private theorem cover5LLRRLRLLLRLLLLRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRLLLRLLLLRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 192) true)
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.witness (-192 / 95) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 192) true)
              (Tree.witness (-2) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (-11 / 48) true))
                (Tree.witness (41 / 192) false))
              (Tree.witness (-64 / 31) true))))
        (Tree.witness (-23 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 16) true)
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.witness (-64 / 31) true)))
          (Tree.witness (5 / 24) false))
        (Tree.witness (-43 / 192) true)))
    (Tree.witness (-192 / 91) true))

private theorem cover5LLRRLRLLLRLLLLRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1), (-7 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1), (-7 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRLLLRLLLLRRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 11) true)
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.witness (-192 / 91) true)))
            (Tree.witness (192 / 23) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.witness (5 / 24) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.witness (-43 / 192) true))
                (Tree.witness (11 / 48) false)))
            (Tree.split
              (Tree.witness (96 / 11) true)
              (Tree.split
                (Tree.witness (96 / 11) true)
                (Tree.witness (7 / 32) false)))))
        (Tree.witness (-11 / 48) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 6) true)
              (Tree.witness (-192 / 91) true))
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 24) false)
                  (Tree.witness (192 / 25) true))
                (Tree.witness (13 / 64) false))))
          (Tree.witness (19 / 96) false))
        (Tree.witness (-41 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 23) true)
          (Tree.split
            (Tree.witness (-96 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 31) true)
                  (Tree.split
                    (Tree.witness (192 / 25) true)
                    (Tree.split
                      (Tree.witness (-48 / 23) true)
                      (Tree.witness (192 / 25) true))))
                (Tree.witness (-32 / 15) true))
              (Tree.witness (-192 / 95) true))))
        (Tree.split
          (Tree.witness (-15 / 64) true)
          (Tree.split
            (Tree.witness (-1 / 4) true)
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 89) true))))))
      (Tree.split
        (Tree.witness (-32 / 15) true)
        (Tree.split
          (Tree.witness (-64 / 29) true)
          (Tree.split
            (Tree.witness (-5 / 24) true)
            (Tree.split
              (Tree.witness (-13 / 64) true)
              (Tree.witness (-32 / 15) true)))))))

private theorem cover5LLRRLRLLLRLLLLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRLLLRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLLLLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1), (-7 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRLLLLRRL) (hr.symm ▸ cover5LLRRLRLLLRLLLLRRR)


private theorem cover5LLRRLRLLLRLLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRLLLLRL) (hr.symm ▸ cover5LLRRLRLLLRLLLLRR)


private theorem cover5LLRRLRLLLRLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRLLLLL) (hr.symm ▸ cover5LLRRLRLLLRLLLLR)

private def cover5LLRRLRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (15 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 16) true)
          (Tree.witness (-192 / 89) true))
        (Tree.split
          (Tree.witness (-5 / 32) true)
          (Tree.witness (-96 / 43) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 96) true)
          (Tree.witness (-64 / 29) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-41 / 192) true))
            (Tree.witness (-11 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.witness (-16 / 7) true))
            (Tree.witness (19 / 96) false))))))

private theorem cover5LLRRLRLLLRLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 cover5LLRRLRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRLLLL) (hr.symm ▸ cover5LLRRLRLLLRLLLR)

private def cover5LLRRLRLLLRLLRTree : Tree :=
  (Tree.witness (-24 / 11) true)

private theorem cover5LLRRLRLLLRLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover5LLRRLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRLLL) (hr.symm ▸ cover5LLRRLRLLLRLLR)

public theorem cover5LLRRLRLLLRLL_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := cover5LLRRLRLLLRLL
private def cover5LLRRRRRLLLRLRRLLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 35) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 35) true)
                      (Tree.split
                        (Tree.witness (16 / 3) true)
                        (Tree.split
                          (Tree.witness (-192 / 157) false)
                          (Tree.witness (16 / 3) true))))
                    (Tree.witness (192 / 35) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 3) true)
                      (Tree.split
                        (Tree.witness (192 / 37) true)
                        (Tree.split
                          (Tree.witness (31 / 192) false)
                          (Tree.witness (192 / 37) true))))
                    (Tree.witness (16 / 3) true)))
                (Tree.witness (16 / 3) true))))
          (Tree.witness (96 / 17) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 6) false)
                      (Tree.split
                        (Tree.witness (16 / 3) true)
                        (Tree.witness (31 / 192) false)))
                    (Tree.witness (192 / 35) true)))
                (Tree.witness (16 / 3) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (192 / 37) true))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (192 / 37) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 6) false)
                      (Tree.split
                        (Tree.witness (192 / 37) true)
                        (Tree.witness (31 / 192) false)))
                    (Tree.witness (16 / 3) true))))))
          (Tree.witness (16 / 3) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 17) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 35) true)
                    (Tree.witness (-7 / 12) true))
                  (Tree.witness (192 / 35) true)))
              (Tree.witness (192 / 35) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.witness (16 / 3) true))
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.witness (-16 / 13) false)
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.witness (16 / 3) true))))))
        (Tree.witness (16 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.witness (192 / 35) true))
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.witness (192 / 37) true)))
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-115 / 192) true)))))
        (Tree.split
          (Tree.witness (192 / 35) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (192 / 37) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-48 / 19) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.split
                      (Tree.witness (-55 / 96) true)
                      (Tree.witness (-64 / 25) true)))
                  (Tree.witness (192 / 37) true)))
              (Tree.witness (-59 / 192) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.split
                    (Tree.witness (-192 / 157) false)
                    (Tree.witness (16 / 3) true)))
                (Tree.witness (-192 / 157) false))
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-115 / 192) true))))
          (Tree.witness (96 / 19) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 157) false)
            (Tree.split
              (Tree.witness (-96 / 77) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (-96 / 77) false))
                (Tree.witness (-96 / 79) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.witness (192 / 37) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 19) true)
                      (Tree.split
                        (Tree.witness (-48 / 19) true)
                        (Tree.witness (192 / 37) true)))
                    (Tree.witness (192 / 37) true)))
                (Tree.witness (-48 / 19) true))
              (Tree.witness (96 / 19) true)))))
      (Tree.witness (-96 / 77) false))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 35) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 155) false)
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 37) true))
        (Tree.witness (-192 / 155) false))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (16 / 3) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-29 / 48) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-115 / 192) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 19) true)
                (Tree.split
                  (Tree.witness (-192 / 77) true)
                  (Tree.witness (-115 / 192) true)))
              (Tree.witness (96 / 19) true))))
        (Tree.witness (16 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.witness (-115 / 192) true))
                  (Tree.witness (-115 / 192) true)))
              (Tree.witness (192 / 37) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.witness (192 / 37) true))
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (192 / 37) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.witness (-19 / 32) true))
                  (Tree.witness (-113 / 192) true))))))
        (Tree.witness (192 / 37) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 19) true)
                (Tree.witness (192 / 37) true))
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.witness (-115 / 192) true))))
          (Tree.witness (31 / 192) false))
        (Tree.witness (-16 / 13) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (16 / 3) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (5 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (5 / 32)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.witness (-48 / 19) true))
              (Tree.witness (192 / 37) true)))
          (Tree.witness (192 / 37) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (192 / 37) true)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.witness (-64 / 25) true))
              (Tree.witness (192 / 37) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 25) true)
          (Tree.split
            (Tree.witness (-64 / 25) true)
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.witness (96 / 19) true))))
        (Tree.witness (-64 / 25) true)))
    (Tree.split
      (Tree.witness (192 / 37) true)
      (Tree.split
        (Tree.witness (96 / 19) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 77) false)
            (Tree.witness (-19 / 32) true))
          (Tree.witness (96 / 19) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (192 / 37) true))
                (Tree.witness (31 / 192) false)))
            (Tree.witness (192 / 37) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (192 / 37) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (96 / 19) true))))
            (Tree.witness (192 / 37) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (96 / 19) true))
                (Tree.witness (31 / 192) false)))
            (Tree.witness (96 / 19) true))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-113 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 25) true)
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.witness (-64 / 25) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.witness (96 / 19) true))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.witness (-64 / 25) true)
                    (Tree.split
                      (Tree.witness (1 / 6) false)
                      (Tree.witness (96 / 19) true)))))
              (Tree.witness (-48 / 19) true))
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (-115 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.witness (-115 / 192) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (96 / 19) true)))
              (Tree.witness (-64 / 25) true)))
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (31 / 192) false))))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 37) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (192 / 37) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (96 / 19) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (96 / 19) true))))
            (Tree.witness (192 / 37) true))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-27 / 64), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-27 / 64), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (5 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (5 / 32), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 37) true)))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-19 / 32) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 155) false)
                  (Tree.witness (-19 / 32) true)))
              (Tree.witness (-64 / 51) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.witness (-64 / 25) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (96 / 19) true)))
    (Tree.witness (-115 / 192) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (96 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 25) true)
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.witness (192 / 37) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-96 / 37) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (192 / 37) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLLTree : Tree :=
  (Tree.witness (96 / 19) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 37) true)
      (Tree.split
        (Tree.witness (96 / 19) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 25) true)
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.witness (96 / 19) true)))
          (Tree.witness (96 / 19) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 37) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-49 / 192) true))))
              (Tree.witness (192 / 37) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.witness (192 / 37) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-64 / 25) true))
              (Tree.witness (96 / 19) true)))
          (Tree.witness (96 / 19) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.witness (-96 / 37) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 25) true)
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (96 / 19) true)))
                    (Tree.witness (96 / 19) true))
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.witness (-64 / 25) true)
                      (Tree.split
                        (Tree.witness (-49 / 192) true)
                        (Tree.witness (96 / 19) true)))))
                (Tree.witness (-64 / 25) true))
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 19) true)
                      (Tree.split
                        (Tree.witness (-64 / 25) true)
                        (Tree.witness (96 / 19) true)))
                    (Tree.witness (96 / 19) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 37) true)
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.split
                          (Tree.witness (31 / 192) false)
                          (Tree.witness (-19 / 32) true))))
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.split
                        (Tree.witness (-64 / 25) true)
                        (Tree.witness (96 / 19) true))))))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (96 / 19) true))))))
    (Tree.witness (96 / 19) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 25) true)
        (Tree.witness (96 / 19) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 19) true)
                (Tree.split
                  (Tree.witness (-48 / 19) true)
                  (Tree.witness (-113 / 192) true)))
              (Tree.witness (192 / 37) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.split
                  (Tree.witness (-48 / 19) true)
                  (Tree.split
                    (Tree.witness (192 / 37) true)
                    (Tree.witness (-115 / 192) true))))
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (96 / 19) true)))))
          (Tree.witness (-64 / 25) true))
        (Tree.split
          (Tree.witness (192 / 37) true)
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (64 / 13) true))))))
    (Tree.split
      (Tree.witness (64 / 13) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 25) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 37) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.witness (96 / 19) true)))
            (Tree.witness (96 / 19) true)))
        (Tree.witness (-64 / 25) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 37) true)
            (Tree.split
              (Tree.witness (-64 / 25) true)
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (-64 / 25) true)))))
          (Tree.witness (-96 / 37) true))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (96 / 19) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (-64 / 25) true))
                (Tree.witness (96 / 19) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 13) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (64 / 13) true)))
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-115 / 192) true)))
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 19) true)
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.split
                      (Tree.witness (-96 / 37) true)
                      (Tree.witness (64 / 13) true))))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.witness (96 / 19) true))
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.witness (-115 / 192) true))))
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-96 / 37) true)
              (Tree.split
                (Tree.witness (-64 / 25) true)
                (Tree.split
                  (Tree.witness (64 / 13) true)
                  (Tree.witness (-60607241 / 100000000) true)))))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (64 / 13) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.witness (64 / 13) true)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (15 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (15 / 32), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRLR)

private def cover5LLRRRRRLLLRLRRLLLRRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (192 / 37) true)
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (64 / 13) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (3 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRRLRR)

public theorem cover5LLRRRRRLLLRLRRLLLRRRLR_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRRRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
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
                    (Tree.witness (-1638027 / 6250000) true))))))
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 64) true)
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
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (5 / 32) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (5 / 32) false)))))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-192 / 149) false))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))))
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
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (133 / 256), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRL_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLRL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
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
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-192 / 149) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-13 / 48) true)))
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.witness (-39 / 64) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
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
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-48 / 37) false))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-13 / 48) true)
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-59 / 96) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-48 / 37) false)))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-48 / 37) false)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-13 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (32 / 7) true))))))
        (Tree.witness (32 / 7) true)))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.witness (-48 / 37) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-13 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (155 / 256), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (155 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
          (Tree.witness (32 / 7) true)
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-119 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-119 / 192) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-59 / 96) true))))
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (-17 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (32 / 7) true)))
          (Tree.split
            (Tree.witness (-59 / 96) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-119 / 192) true)))))))
    (Tree.witness (-13 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (155 / 256), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (155 / 256), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (155 / 256), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (155 / 256), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-48 / 37) false)))))
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (77 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (77 / 128), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (32 / 7) true)))))))
    (Tree.split
      (Tree.witness (-48 / 37) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-48 / 37) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-48 / 37) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRLTree : Tree :=
  (Tree.split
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-48 / 37) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-64 / 49) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-48 / 37) false))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))
              (Tree.witness (192 / 41) true)))))
      (Tree.witness (-192 / 149) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (32 / 7) true))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-119 / 192) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-119 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (32 / 7) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 96) true)
                      (Tree.witness (-48 / 37) false))
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-48 / 37) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true))))))))
          (Tree.witness (-48 / 37) false))))
    (Tree.witness (-13 / 48) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 37) false)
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
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-64 / 49) false))))))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false))))))
          (Tree.witness (-48 / 37) false))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-64 / 49) false))
            (Tree.witness (-48 / 37) false)))))
    (Tree.witness (-48 / 37) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-48 / 37) false))
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-59 / 96) true))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-119 / 192) true)
                        (Tree.witness (32 / 7) true))
                      (Tree.witness (-64 / 49) false)))
                  (Tree.witness (32 / 7) true))))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-48 / 37) false)
                          (Tree.witness (-59 / 96) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-48 / 37) false))
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-59 / 96) true))))))
          (Tree.witness (-48 / 37) false))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-119 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-64 / 49) false)))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-17 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-64 / 49) false))
                    (Tree.witness (-48 / 37) false))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (157 / 256), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (157 / 256), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-59 / 96) true)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true)))))
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-64 / 49) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-13 / 48) true))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-64 / 49) false)))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLLTree : Tree :=
  (Tree.witness (-64 / 49) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-48 / 37) false)))))
                (Tree.witness (-64 / 49) false))
              (Tree.witness (-48 / 37) false))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-48 / 37) false))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (32 / 7) true))
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (29 / 192) false))))
                  (Tree.witness (-48 / 37) false)))))
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-48 / 37) false))))))
        (Tree.witness (-48 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-119 / 192) true))))
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (-119 / 192) true))))))
        (Tree.witness (-48 / 37) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (73 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (73 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (-48 / 37) false))
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.witness (-48 / 37) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (32 / 7) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (73 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (73 / 256), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-64 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-64 / 49) false)))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (29 / 192) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-48 / 37) false)))))
            (Tree.witness (-64 / 49) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (159 / 256), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (159 / 256), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (159 / 256), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (159 / 256), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRRTree : Tree :=
  (Tree.witness (-48 / 37) false)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (137 / 256), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (137 / 256), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-93 / 256), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-11 / 64), (-93 / 256), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRRTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-64 / 49) false))))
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

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (37 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (37 / 128), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (79 / 128), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (79 / 128), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-64 / 49) false))
            (Tree.witness (-192 / 149) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (39 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (39 / 64), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (-64 / 49) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (-48 / 37) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLRRRLL

end CFM.Six.PhaseCover
