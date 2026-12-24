module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0LRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.witness (64 / 49) false))
        (Tree.split
          (Tree.witness (-113 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (192 / 163) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (5 / 48) true))
                (Tree.split
                  (Tree.witness (192 / 157) false)
                  (Tree.witness (15679283 / 100000000) true)))
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.witness (3 / 32) true))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (192 / 163) false))))
    (Tree.split
      (Tree.witness (-37 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.witness (192 / 163) false))
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (24 / 19) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (96 / 77) false))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover0LRLRR : Exterior true true true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 cover0LRLRRTree (by decide +kernel)

public theorem cover0LRLRR_checked : Exterior true true true (⟨(-1), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover0LRLRR
private def cover5LLRRLRLLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 61) false)
    (Tree.split
      (Tree.witness (-64 / 31) true)
      (Tree.witness (-107 / 192) true)))

private theorem cover5LLRRLRLLLRLRRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRLLLRLRRLLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-24 / 11) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 175) false)
              (Tree.witness (8) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.witness (-32 / 15) true))
                (Tree.witness (-192 / 181) false))
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.witness (-25 / 48) true))))
          (Tree.split
            (Tree.witness (192 / 25) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.witness (-96 / 43) true))
              (Tree.witness (192 / 23) true))))
        (Tree.split
          (Tree.witness (-192 / 173) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 89) true)
              (Tree.split
                (Tree.witness (8) true)
                (Tree.witness (-48 / 43) false)))
            (Tree.split
              (Tree.witness (-96 / 43) true)
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.witness (-192 / 85) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 185) false)
          (Tree.split
            (Tree.witness (-32 / 29) false)
            (Tree.split
              (Tree.witness (-32 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-91 / 192) true)
                  (Tree.witness (-192 / 173) false))
                (Tree.witness (-33 / 64) true)))))
        (Tree.witness (-12 / 11) false))))

private theorem cover5LLRRLRLLLRLRRLRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRLLLRLRRLRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 23) true)
          (Tree.split
            (Tree.witness (-96 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 96) true)
                (Tree.witness (-192 / 91) true))
              (Tree.witness (-103 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.witness (-96 / 43) true))
              (Tree.witness (-192 / 89) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 89) true))
              (Tree.witness (-192 / 91) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-5 / 12) true))
                    (Tree.witness (-7 / 16) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 89) true)
                    (Tree.split
                      (Tree.witness (-32 / 15) true)
                      (Tree.split
                        (Tree.witness (96 / 13) true)
                        (Tree.witness (-32 / 15) true))))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-29 / 64) true)
                (Tree.witness (-192 / 89) true))))))
      (Tree.split
        (Tree.witness (-32 / 15) true)
        (Tree.split
          (Tree.witness (-24 / 11) true)
          (Tree.split
            (Tree.witness (-32 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 89) true)
                  (Tree.split
                    (Tree.witness (-64 / 29) true)
                    (Tree.split
                      (Tree.witness (-24 / 11) true)
                      (Tree.split
                        (Tree.witness (48 / 7) true)
                        (Tree.witness (-24 / 11) true)))))
                (Tree.witness (-64 / 29) true))
              (Tree.witness (-192 / 89) true))))))
    (Tree.witness (-32 / 15) true))

private theorem cover5LLRRLRLLLRLRRLRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRLLLRLRRLRRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (8) true)
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (96 / 13) true)))
          (Tree.witness (-17 / 32) true))
        (Tree.split
          (Tree.witness (192 / 23) true)
          (Tree.witness (-35 / 64) true)))
      (Tree.witness (-101 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (8) true)
          (Tree.split
            (Tree.witness (-7 / 16) true)
            (Tree.witness (-192 / 85) true)))
        (Tree.witness (192 / 25) true))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 9) true)
          (Tree.witness (-27 / 64) true))
        (Tree.split
          (Tree.witness (192 / 23) true)
          (Tree.witness (-47 / 96) true)))))

private theorem cover5LLRRLRLLLRLRRLRRRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRLLLRLRRLRRRLLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-24 / 11) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.witness (8) true))
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.split
              (Tree.witness (-48 / 43) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 13) true)
                  (Tree.witness (-9 / 16) true))
                (Tree.witness (-107 / 192) true)))))
        (Tree.witness (-9 / 16) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 15) true)
                (Tree.witness (-35 / 64) true))
              (Tree.witness (-53 / 96) true)))
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.witness (-64 / 29) true)
              (Tree.witness (37 / 192) false))))
        (Tree.witness (-109 / 192) true))
      (Tree.witness (-107 / 192) true)))

private theorem cover5LLRRLRLLLRLRRLRRRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) 0 cover5LLRRLRLLLRLRRLRRRLRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 9) true)
          (Tree.split
            (Tree.witness (-96 / 43) true)
            (Tree.witness (192 / 29) true)))
        (Tree.witness (-24 / 11) true))
      (Tree.split
        (Tree.witness (96 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 43) false)
              (Tree.witness (-101 / 192) true))
            (Tree.witness (96 / 13) true))
          (Tree.split
            (Tree.witness (-64 / 57) false)
            (Tree.witness (192 / 31) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 29) true)
                (Tree.witness (96 / 13) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 7) true)
                  (Tree.witness (-24 / 11) true))
                (Tree.witness (48 / 7) true)))
            (Tree.witness (48 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 11) true)
                (Tree.split
                  (Tree.witness (64 / 9) true)
                  (Tree.witness (-64 / 29) true)))
              (Tree.split
                (Tree.witness (-96 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 9) true)
                    (Tree.witness (3 / 16) false))
                  (Tree.witness (-96 / 43) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 85) true)
                (Tree.witness (48 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 29) true)
                  (Tree.witness (-64 / 29) true))
                (Tree.witness (32 / 5) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 11) true)
            (Tree.split
              (Tree.witness (-96 / 43) true)
              (Tree.split
                (Tree.witness (-24 / 11) true)
                (Tree.split
                  (Tree.witness (192 / 29) true)
                  (Tree.witness (-101 / 192) true)))))
          (Tree.witness (-96 / 43) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 9) true)
                  (Tree.witness (-35 / 64) true))
                (Tree.witness (64 / 9) true)))
            (Tree.witness (64 / 9) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 96) true)
            (Tree.witness (192 / 29) true))
          (Tree.split
            (Tree.witness (-53 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 7) true)
                (Tree.witness (192 / 29) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 5) true)
                  (Tree.witness (-101 / 192) true))
                (Tree.witness (192 / 31) true))))))))

private theorem cover5LLRRLRLLLRLRRLRRRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 0 cover5LLRRLRLLLRLRRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRRLRRRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRLRRLRRRLRL) (hr.symm ▸ cover5LLRRLRLLLRLRRLRRRLRR)


private theorem cover5LLRRLRLLLRLRRLRRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRLRRLRRRLL) (hr.symm ▸ cover5LLRRLRLLLRLRRLRRRLR)

private def cover5LLRRLRLLLRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 24) true)
    (Tree.split
      (Tree.witness (-109 / 192) true)
      (Tree.split
        (Tree.witness (-96 / 85) false)
        (Tree.split
          (Tree.witness (-24 / 11) true)
          (Tree.witness (-13 / 24) true)))))

private theorem cover5LLRRLRLLLRLRRLRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover5LLRRLRLLLRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRRLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRLRRLRRRL) (hr.symm ▸ cover5LLRRLRLLLRLRRLRRRR)


private theorem cover5LLRRLRLLLRLRRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRLRRLRRL) (hr.symm ▸ cover5LLRRLRLLLRLRRLRRR)


private theorem cover5LLRRLRLLLRLRRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRLRRLRL) (hr.symm ▸ cover5LLRRLRLLLRLRRLRR)


private theorem cover5LLRRLRLLLRLRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRLRRLL) (hr.symm ▸ cover5LLRRLRLLLRLRRLR)

private def cover5LLRRLRLLLRLRRRLTree : Tree :=
  (Tree.witness (-192 / 167) false)

private theorem cover5LLRRLRLLLRLRRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRLLLRLRRRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 29) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 29) false)
          (Tree.split
            (Tree.witness (-192 / 85) true)
            (Tree.split
              (Tree.witness (-96 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 29) true)
                  (Tree.witness (-96 / 41) true))
                (Tree.witness (-96 / 85) false)))))
        (Tree.split
          (Tree.witness (-64 / 57) false)
          (Tree.split
            (Tree.witness (-64 / 55) false)
            (Tree.split
              (Tree.witness (-16 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-8 / 7) false)
                    (Tree.witness (-64 / 27) true))
                  (Tree.split
                    (Tree.witness (37 / 192) false)
                    (Tree.split
                      (Tree.witness (-192 / 163) false)
                      (Tree.witness (13 / 64) false))))
                (Tree.witness (-8 / 7) false))))))
      (Tree.witness (-192 / 173) false)))

private theorem cover5LLRRLRLLLRLRRRRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRLLLRLRRRRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 43) true)
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.witness (-192 / 83) true)))
    (Tree.witness (-8 / 7) false))

private theorem cover5LLRRLRLLLRLRRRRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRLLLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 169) false)
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.witness (-192 / 173) false))
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.witness (-115 / 192) true))))

private theorem cover5LLRRLRLLLRLRRRRRRLLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (-1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (-1 / 8)⟩ : Box) 0 cover5LLRRLRLLLRLRRRRRRLLLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-16 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 85) true)
              (Tree.witness (64 / 9) true))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.witness (-8 / 7) false))
              (Tree.witness (48 / 7) true)))
          (Tree.witness (48 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 167) false)
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (-96 / 85) false)))
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.witness (-8 / 7) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 83) true)
              (Tree.witness (192 / 29) true))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.witness (-16 / 7) true))
              (Tree.witness (32 / 5) true)))))
      (Tree.witness (-192 / 83) true)))

private theorem cover5LLRRLRLLLRLRRRRRRLLRL : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-5 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) 1 cover5LLRRLRLLLRLRRRRRRLLRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRRRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 85) true)
          (Tree.witness (35 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 85) true)
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.witness (-192 / 85) true)))
          (Tree.split
            (Tree.witness (-16 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (35 / 192) false))
              (Tree.witness (-16 / 7) true)))))
      (Tree.split
        (Tree.witness (17 / 96) false)
        (Tree.split
          (Tree.witness (-96 / 41) true)
          (Tree.witness (17 / 96) false))))
    (Tree.witness (-192 / 85) true))

private theorem cover5LLRRLRLLLRLRRRRRRLLRRL : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) 2 cover5LLRRLRLLLRLRRRRRRLLRRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRRRRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (-16 / 7) true))
            (Tree.split
              (Tree.witness (64 / 9) true)
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.witness (19 / 96) false))))
          (Tree.witness (3 / 16) false))
        (Tree.split
          (Tree.witness (32 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.witness (32 / 5) true))))
            (Tree.witness (192 / 29) true))))
      (Tree.split
        (Tree.witness (17 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-96 / 41) true))
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (3 / 16) false))))
          (Tree.witness (17 / 96) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 169) false)
          (Tree.witness (-37 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 85) true)
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.witness (-96 / 83) false)))
          (Tree.split
            (Tree.witness (-16 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (32 / 5) true)))
              (Tree.witness (-96 / 41) true)))))
      (Tree.split
        (Tree.witness (-96 / 83) false)
        (Tree.split
          (Tree.witness (-96 / 41) true)
          (Tree.split
            (Tree.witness (-192 / 83) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.split
                    (Tree.witness (6) true)
                    (Tree.witness (17 / 96) false)))
                (Tree.witness (11 / 64) false))
              (Tree.witness (-192 / 83) true)))))))

private theorem cover5LLRRLRLLLRLRRRRRRLLRRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) 2 cover5LLRRLRLLLRLRRRRRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRRRRRRLLRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) := by
  have hl : left (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) 1 = (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) 1 = (⟨(-5 / 16), (-1 / 4), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRLRRRRRRLLRRL) (hr.symm ▸ cover5LLRRLRLLLRLRRRRRRLLRRR)


private theorem cover5LLRRLRLLLRLRRRRRRLLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-5 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) 0 = (⟨(-5 / 16), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRLRRRRRRLLRL) (hr.symm ▸ cover5LLRRLRLLLRLRRRRRRLLRR)


private theorem cover5LLRRLRLLLRLRRRRRRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (-1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRLRRRRRRLLL) (hr.symm ▸ cover5LLRRLRLLLRLRRRRRRLLR)

private def cover5LLRRLRLLLRLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (3 / 16) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 41) true)
                  (Tree.split
                    (Tree.witness (192 / 31) true)
                    (Tree.witness (-48 / 41) false)))
                (Tree.witness (37 / 192) false)))
            (Tree.witness (17 / 96) false))
          (Tree.witness (-64 / 55) false)))
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.witness (-32 / 27) false)
                (Tree.witness (11 / 64) false)))
            (Tree.witness (1 / 6) false))))))

private theorem cover5LLRRLRLLLRLRRRRRRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRLLLRLRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRRRRRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRLRRRRRRLL) (hr.symm ▸ cover5LLRRLRLLLRLRRRRRRLR)

private def cover5LLRRLRLLLRLRRRRRRRTree : Tree :=
  (Tree.witness (-192 / 167) false)

private theorem cover5LLRRLRLLLRLRRRRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 cover5LLRRLRLLLRLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRRRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRLRRRRRRL) (hr.symm ▸ cover5LLRRLRLLLRLRRRRRRR)


private theorem cover5LLRRLRLLLRLRRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRLRRRRRL) (hr.symm ▸ cover5LLRRLRLLLRLRRRRRR)


private theorem cover5LLRRLRLLLRLRRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRLRRRRL) (hr.symm ▸ cover5LLRRLRLLLRLRRRRR)


private theorem cover5LLRRLRLLLRLRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRLRRRL) (hr.symm ▸ cover5LLRRLRLLLRLRRRR)


private theorem cover5LLRRLRLLLRLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRLRRL) (hr.symm ▸ cover5LLRRLRLLLRLRRR)

public theorem cover5LLRRLRLLLRLRR_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := cover5LLRRLRLLLRLRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-8 / 3) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-8 / 3) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-203 / 512), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-203 / 512), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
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
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (257 / 512), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (257 / 512), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (-29 / 48) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (-29 / 48) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (285 / 512), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (285 / 512), (31 / 128), (63 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-29 / 48) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-8 / 3) true))))))))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-8 / 3) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (285 / 512), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (285 / 512), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (285 / 512), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (285 / 512), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (257 / 512), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (257 / 512), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-203 / 512), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-203 / 512), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-8 / 3) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 18699419) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-29 / 48) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-8 / 3) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true)))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 18699419) true))))
    (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 18699419) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-8 / 3) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (143 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (143 / 256), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (129 / 256), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (129 / 256), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLLR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLLRLRLRRLLLRRRRLRRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-192 / 71) true))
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
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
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
                          (Tree.witness (-50000000 / 18699419) true))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-192 / 149) false))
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
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-53 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRLLTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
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
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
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
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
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
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (73 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (73 / 128), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRLTree : Tree :=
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
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-53 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (73 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (73 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))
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
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-192 / 149) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-13 / 48) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-50000000 / 18699419) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-97 / 256), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-13 / 48) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 48) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (73 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (73 / 128), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 49) false)
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-192 / 149) false))
      (Tree.split
        (Tree.witness (9 / 64) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (9 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (7 / 48) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.witness (-96 / 73) false)))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (13 / 96) false))))))
          (Tree.witness (13 / 96) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-64 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (25 / 192) false))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (-96 / 73) false)))
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 145) false)
                  (Tree.witness (-29 / 96) true))
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (-192 / 145) false)
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRRRRL_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-3 / 8), (-11 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRRRRL
private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (48 / 11) true)))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (48 / 11) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (48 / 11) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.split
                        (Tree.witness (48 / 11) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-192 / 143) false)
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (48 / 11) true)))
                          (Tree.witness (-1638027 / 6250000) true))))))
                (Tree.witness (-1638027 / 6250000) true))))))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-13 / 48) true)
                            (Tree.witness (13 / 96) false))
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 71) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-4 / 3) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-4 / 3) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-96 / 71) false))
                      (Tree.witness (-4 / 3) false))
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (-4 / 3) false))))
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.witness (-55 / 192) true)))
            (Tree.witness (-192 / 143) false))))
      (Tree.witness (-19 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-4 / 3) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-4 / 3) false))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 43) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-96 / 71) false))
                    (Tree.witness (48 / 11) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25 / 192) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (25 / 192) false)))
                    (Tree.witness (64 / 15) true)))
                (Tree.witness (64 / 15) true))))
          (Tree.witness (192 / 43) true)))
      (Tree.witness (48 / 11) true)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-192 / 145) false))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (-4 / 3) false))
                    (Tree.witness (48 / 11) true)))
                (Tree.witness (48 / 11) true)))
            (Tree.witness (-96 / 71) false))
          (Tree.witness (48 / 11) true)))
      (Tree.witness (64 / 15) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-64 / 47) false))
                    (Tree.witness (48 / 11) true))))
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (64 / 15) true))
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.witness (-96 / 71) false))))))
            (Tree.witness (-192 / 143) false))
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.witness (-96 / 71) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-64 / 47) false))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (64 / 15) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-192 / 143) false))))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (64 / 15) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLLRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-5 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLLR)

public theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRLLRRRRLLL
private def cover6RLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (13 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (49 / 192) false)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 24) false)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-1) true))))))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.witness (59 / 192) false)
          (Tree.split
            (Tree.witness (25 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (15 / 64) false)))
              (Tree.witness (41 / 192) false))))))
    (Tree.split
      (Tree.witness (1 / 4) false)
      (Tree.split
        (Tree.witness (13 / 64) false)
        (Tree.witness (5 / 24) false))))

private theorem cover6RLLLLLL : Exterior false false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover6RLLLLLLTree (by decide +kernel)

private def cover6RLLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 32) false)
        (Tree.split
          (Tree.witness (-59 / 64) true)
          (Tree.split
            (Tree.witness (12 / 7) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 16) false)
                  (Tree.witness (-1) true))
                (Tree.witness (-1) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 24) true)
          (Tree.witness (55 / 192) false))
        (Tree.witness (-1) true)))
    (Tree.split
      (Tree.witness (21 / 64) false)
      (Tree.split
        (Tree.witness (53 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 96) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (9 / 32) false)))
          (Tree.witness (1 / 3) false)))))

private theorem cover6RLLLLLRLL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover6RLLLLLRLLTree (by decide +kernel)

private def cover6RLLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.witness (-191 / 192) true))
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true)))
        (Tree.witness (-1) true))
      (Tree.witness (-1) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 64) false)
            (Tree.split
              (Tree.witness (-64 / 33) false)
              (Tree.witness (29 / 96) false)))
          (Tree.split
            (Tree.witness (25 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 16) false)
                  (Tree.witness (-48 / 25) false))
                (Tree.witness (-1) true))
              (Tree.witness (17 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (59 / 192) false))
            (Tree.witness (-48 / 25) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 95) false)
                (Tree.witness (-1) true))
              (Tree.witness (9 / 32) false))
            (Tree.witness (-48 / 23) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 16) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.witness (55 / 192) false)
                (Tree.witness (-1) true))))
          (Tree.split
            (Tree.witness (15 / 64) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (23 / 96) false))))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (53 / 192) false))
            (Tree.witness (-1) true))))))

private theorem cover6RLLLLLRLR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover6RLLLLLRLRTree (by decide +kernel)


private theorem cover6RLLLLLRL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6RLLLLLRLL) (hr.symm ▸ cover6RLLLLLRLR)

private def cover6RLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 64) false)
        (Tree.witness (48 / 29) false))
      (Tree.split
        (Tree.witness (1 / 4) false)
        (Tree.witness (64 / 39) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 4) false)
        (Tree.witness (24 / 17) false))
      (Tree.split
        (Tree.witness (23 / 96) false)
        (Tree.split
          (Tree.witness (55 / 192) false)
          (Tree.witness (192 / 127) false)))))

private theorem cover6RLLLLLRRL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover6RLLLLLRRLTree (by decide +kernel)

private def cover6RLLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 48) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-1) true))))
        (Tree.witness (37 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (23 / 96) false)
                    (Tree.witness (-1) true)))
                (Tree.witness (-1) true))
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (8 / 5) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1) true)))
            (Tree.split
              (Tree.witness (48 / 31) false)
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.witness (8 / 5) false))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1) true)))))))
    (Tree.split
      (Tree.witness (19 / 96) false)
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.witness (-1) true)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover6RLLLLLRRRL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover6RLLLLLRRRLTree (by decide +kernel)

private def cover6RLLLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.witness (-5 / 16) true))
                (Tree.witness (41 / 192) false)))
            (Tree.witness (41 / 192) false))
          (Tree.witness (7 / 32) false)))
      (Tree.witness (13 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 96) false)
              (Tree.witness (96 / 65) false))
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (3 / 2) false))))
          (Tree.witness (49 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 95) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 63) true)
                    (Tree.witness (15 / 64) false))
                  (Tree.witness (-61 / 192) true)))
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 64) false)
              (Tree.witness (-24 / 11) false))
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.split
                (Tree.witness (-96 / 95) true)
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (-24 / 23) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 43) false)
          (Tree.witness (11 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.witness (-61 / 192) true))
                (Tree.witness (-5 / 16) true)))
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.witness (-11 / 32) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.witness (-16 / 7) false))
                (Tree.witness (32 / 23) false)))
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.split
                    (Tree.witness (-32 / 31) true)
                    (Tree.witness (19 / 96) false)))
                (Tree.witness (35 / 192) false))))))))

private theorem cover6RLLLLLRRRRL : Exterior false false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover6RLLLLLRRRRLTree (by decide +kernel)

private def cover6RLLLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (13 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (-1) true))
            (Tree.witness (-1) true))
          (Tree.witness (11 / 48) false))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.witness (-1) true))
            (Tree.witness (-192 / 191) true))))
      (Tree.split
        (Tree.witness (7 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1) true))
            (Tree.witness (17 / 96) false))
          (Tree.witness (3 / 16) false)))))

private theorem cover6RLLLLLRRRRR : Exterior false false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover6RLLLLLRRRRRTree (by decide +kernel)


private theorem cover6RLLLLLRRRR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover6RLLLLLRRRRL) (hr.symm ▸ cover6RLLLLLRRRRR)


private theorem cover6RLLLLLRRR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6RLLLLLRRRL) (hr.symm ▸ cover6RLLLLLRRRR)


private theorem cover6RLLLLLRR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6RLLLLLRRL) (hr.symm ▸ cover6RLLLLLRRR)


private theorem cover6RLLLLLR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6RLLLLLRL) (hr.symm ▸ cover6RLLLLLRR)


private theorem cover6RLLLLL : Exterior false false true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6RLLLLLL) (hr.symm ▸ cover6RLLLLLR)

private def cover6RLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 48) false)
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.witness (17 / 64) false)))
          (Tree.witness (-1) true))
        (Tree.witness (55 / 192) false))
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (47 / 192) false)
                (Tree.witness (-1) true))
              (Tree.witness (23 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 64) false)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (7 / 32) false)
                (Tree.witness (-96 / 95) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 63) true)
              (Tree.witness (-12 / 11) true))
            (Tree.witness (-64 / 59) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.split
            (Tree.witness (1 / 4) false)
            (Tree.split
              (Tree.witness (17 / 64) false)
              (Tree.split
                (Tree.witness (48 / 29) false)
                (Tree.witness (19 / 96) false)))))
        (Tree.witness (47 / 192) false))
      (Tree.split
        (Tree.witness (5 / 24) false)
        (Tree.witness (41 / 192) false))))

private theorem cover6RLLLLRL : Exterior false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover6RLLLLRLTree (by decide +kernel)

private def cover6RLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.witness (29 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (29 / 96) false))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (55 / 192) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (9 / 32) false)))))
        (Tree.split
          (Tree.witness (155 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 16) true)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (73 / 96) true)
              (Tree.witness (-1) true))))))
    (Tree.split
      (Tree.witness (-1) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (11 / 48) false))
              (Tree.witness (-1) true)))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))))

private theorem cover6RLLLLRRL : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover6RLLLLRRLTree (by decide +kernel)

private def cover6RLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 113) false)
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.witness (192 / 113) false)
              (Tree.witness (13 / 64) false)))
          (Tree.witness (192 / 115) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (151 / 192) true)
              (Tree.witness (-1) true))
            (Tree.witness (64 / 39) false))
          (Tree.witness (64 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (49 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 32) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (25 / 96) false)))
            (Tree.witness (32 / 21) false)))
        (Tree.split
          (Tree.witness (35 / 48) true)
          (Tree.witness (192 / 133) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1) true))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.witness (-16 / 15) true))
            (Tree.witness (35 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.witness (-32 / 31) true)))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-1) true))
                  (Tree.witness (64 / 43) false))
                (Tree.witness (43 / 192) false))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-64 / 59) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (7 / 32) false))
              (Tree.witness (-96 / 95) true))
            (Tree.witness (13 / 64) false))
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (133 / 192) true))
              (Tree.witness (-64 / 61) true)))))))

private theorem cover6RLLLLRRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 cover6RLLLLRRRTree (by decide +kernel)


private theorem cover6RLLLLRR : Exterior false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6RLLLLRRL) (hr.symm ▸ cover6RLLLLRRR)


private theorem cover6RLLLLR : Exterior false false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6RLLLLRL) (hr.symm ▸ cover6RLLLLRR)


private theorem cover6RLLLL : Exterior false false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover6RLLLLL) (hr.symm ▸ cover6RLLLLR)

private def cover6RLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (11 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 96) false)
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (47 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (55 / 192) false)
                        (Tree.witness (-1) true))
                      (Tree.witness (7 / 32) false)))
                  (Tree.witness (47 / 192) false))))
            (Tree.witness (13 / 64) false)))
        (Tree.witness (23 / 96) false)))
    (Tree.split
      (Tree.witness (23 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 64) false)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (15 / 64) false)))
                  (Tree.split
                    (Tree.witness (15 / 64) false)
                    (Tree.split
                      (Tree.witness (-96 / 95) true)
                      (Tree.witness (13 / 64) false)))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 96) false)
                    (Tree.split
                      (Tree.witness (-64 / 63) true)
                      (Tree.witness (5 / 24) false)))
                  (Tree.witness (11 / 48) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (15 / 64) false))
                    (Tree.witness (-187 / 192) true))
                  (Tree.split
                    (Tree.witness (17 / 64) false)
                    (Tree.split
                      (Tree.witness (-1) true)
                      (Tree.witness (43 / 192) false))))))
            (Tree.witness (5 / 24) false)))
        (Tree.split
          (Tree.witness (1 / 4) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.split
                (Tree.witness (19 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 48) false)
                    (Tree.split
                      (Tree.witness (-192 / 179) true)
                      (Tree.witness (35 / 192) false)))
                  (Tree.witness (13 / 64) false))))
            (Tree.witness (11 / 64) false))))))

private theorem cover6RLLLR : Exterior false false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 cover6RLLLRTree (by decide +kernel)


private theorem cover6RLLL : Exterior false false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover6RLLLL) (hr.symm ▸ cover6RLLLR)

public theorem cover6RLLL_checked : Exterior false false true (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover6RLLL

end CFM.Six.PhaseCover
