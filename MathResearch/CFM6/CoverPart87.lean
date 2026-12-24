module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3LRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (57 / 64) false)
        (Tree.split
          (Tree.witness (-17 / 24) true)
          (Tree.witness (55 / 64) false)))
      (Tree.witness (53 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-45 / 64) true)
          (Tree.witness (11 / 12) false))
        (Tree.witness (-43 / 64) true))
      (Tree.split
        (Tree.witness (83 / 96) false)
        (Tree.split
          (Tree.witness (-71 / 96) true)
          (Tree.witness (5 / 6) false)))))

private theorem cover3LRLLL : Exterior true false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 cover3LRLLLTree (by decide +kernel)

public theorem cover3LRLLL_checked : Exterior true false false (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover3LRLLL
private def cover5LLRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.witness (-1) false))
                (Tree.split
                  (Tree.witness (47 / 192) false)
                  (Tree.witness (-192 / 191) false)))
              (Tree.witness (15 / 64) false)))
          (Tree.witness (43 / 192) false))
        (Tree.witness (-96 / 91) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 2) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 4) false)
                          (Tree.split
                            (Tree.witness (23 / 96) false)
                            (Tree.witness (-96 / 95) false)))
                        (Tree.witness (43 / 192) false)))
                    (Tree.witness (43 / 192) false))
                  (Tree.witness (-64 / 63) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-35 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (47 / 192) false)
                            (Tree.witness (-103 / 192) true))
                          (Tree.witness (-17 / 32) true))
                        (Tree.witness (-103 / 192) true)))
                    (Tree.witness (11 / 48) false))
                  (Tree.witness (-53 / 96) true)))
              (Tree.split
                (Tree.witness (15 / 64) false)
                (Tree.witness (-107 / 192) true))))
          (Tree.witness (11 / 48) false))
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.split
              (Tree.witness (-192 / 185) false)
              (Tree.witness (-115 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 32) false)
        (Tree.witness (-55 / 96) true))
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.witness (-115 / 192) true))))

private theorem cover5LLRRLRLLLL : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover5LLRRLRLLLLTree (by decide +kernel)

public theorem cover5LLRRLRLLLL_checked : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := cover5LLRRLRLLLL
private def cover5LLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 64) true)
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.witness (-29 / 48) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-19 / 32) true))
      (Tree.witness (-19 / 32) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRLRRLLL : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover5LLRRLRRLLLTree (by decide +kernel)

private def cover5LLRRLRRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 17) true)
          (Tree.split
            (Tree.witness (32 / 3) true)
            (Tree.split
              (Tree.witness (-9 / 16) true)
              (Tree.witness (192 / 23) true))))
        (Tree.witness (32 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 5) true)
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.witness (192 / 19) true)))
          (Tree.witness (-35 / 64) true))
        (Tree.split
          (Tree.witness (12) true)
          (Tree.witness (-37 / 64) true))))
    (Tree.witness (8) true))

private theorem cover5LLRRLRRLLRLLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover5LLRRLRRLLRLLLLTree (by decide +kernel)

private def cover5LLRRLRRLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 192) false)
            (Tree.witness (96 / 11) true))
          (Tree.witness (37 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.witness (-113 / 192) true))
              (Tree.witness (-19 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 7) true)
                    (Tree.witness (5 / 24) false))
                  (Tree.witness (-12 / 11) false))
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.witness (-192 / 173) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.witness (-48 / 43) false))
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.witness (-19 / 32) true)))))
          (Tree.witness (13 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 3) true)
          (Tree.witness (41 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (96 / 11) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 24) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (192 / 23) true))
                    (Tree.witness (19 / 96) false)))
                (Tree.witness (96 / 13) true))
              (Tree.split
                (Tree.witness (37 / 192) false)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.witness (13 / 64) false)
      (Tree.split
        (Tree.witness (41 / 192) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRLRRLLRLLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRRLLRLLLRLTree (by decide +kernel)

private def cover5LLRRLRRLLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 7) true)
        (Tree.split
          (Tree.witness (5 / 24) false)
          (Tree.witness (8) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.split
                  (Tree.witness (192 / 23) true)
                  (Tree.split
                    (Tree.witness (13 / 64) false)
                    (Tree.witness (192 / 25) true))))
              (Tree.witness (192 / 23) true)))
          (Tree.witness (8) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.witness (-192 / 163) false))
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.split
                  (Tree.witness (192 / 25) true)
                  (Tree.witness (41 / 192) false))))
            (Tree.witness (5 / 24) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 13) true)
                (Tree.split
                  (Tree.witness (96 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (13 / 64) false)
                          (Tree.witness (-192 / 167) false))
                        (Tree.witness (48 / 7) true))
                      (Tree.witness (19 / 96) false))
                    (Tree.witness (48 / 7) true))))
              (Tree.witness (96 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.split
                  (Tree.witness (64 / 9) true)
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (192 / 29) true))))
              (Tree.witness (64 / 9) true))))))
    (Tree.witness (96 / 13) true))

private theorem cover5LLRRLRRLLRLLLRRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRRLLRLLLRRLTree (by decide +kernel)

private def cover5LLRRLRRLLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 23) true)
        (Tree.witness (3 / 16) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.split
                  (Tree.witness (192 / 25) true)
                  (Tree.witness (3 / 16) false)))
              (Tree.witness (192 / 25) true))
            (Tree.witness (37 / 192) false))
          (Tree.witness (64 / 9) true))
        (Tree.split
          (Tree.witness (17 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 16) false)
                (Tree.split
                  (Tree.witness (192 / 29) true)
                  (Tree.witness (11 / 64) false)))
              (Tree.witness (48 / 7) true))
            (Tree.witness (11 / 64) false)))))
    (Tree.split
      (Tree.witness (192 / 23) true)
      (Tree.split
        (Tree.witness (192 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.witness (8) true))
            (Tree.witness (17 / 96) false))
          (Tree.witness (96 / 13) true)))))

private theorem cover5LLRRLRRLLRLLLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRRLLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRLRRLLRLLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRRLLRLLLRRL) (hr.symm ▸ cover5LLRRLRRLLRLLLRRR)


private theorem cover5LLRRLRRLLRLLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRRLLRLLLRL) (hr.symm ▸ cover5LLRRLRRLLRLLLRR)


private theorem cover5LLRRLRRLLRLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRRLLRLLLL) (hr.symm ▸ cover5LLRRLRRLLRLLLR)

private def cover5LLRRLRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-35 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-12 / 11) false)
                  (Tree.witness (96 / 11) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (8) true)
                    (Tree.witness (-53 / 96) true))
                  (Tree.witness (8) true)))
              (Tree.witness (192 / 25) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 23) true)
                    (Tree.witness (-103 / 192) true))
                  (Tree.witness (-25 / 48) true))))
            (Tree.witness (-8 / 7) false)))
        (Tree.split
          (Tree.witness (64 / 7) true)
          (Tree.split
            (Tree.witness (64 / 7) true)
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.witness (192 / 25) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-103 / 192) true)
              (Tree.witness (8) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 13) true)
                    (Tree.witness (-37 / 64) true))
                  (Tree.witness (-55 / 96) true))
                (Tree.witness (-37 / 64) true))
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 25) true)
                    (Tree.split
                      (Tree.witness (-25 / 48) true)
                      (Tree.split
                        (Tree.witness (-7 / 12) true)
                        (Tree.witness (48 / 7) true))))
                  (Tree.witness (192 / 25) true)))))
          (Tree.split
            (Tree.witness (-17 / 32) true)
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-103 / 192) true)
                      (Tree.witness (-96 / 85) false))
                    (Tree.witness (-55 / 96) true))
                  (Tree.witness (-9 / 16) true))
                (Tree.witness (-55 / 96) true)))))
        (Tree.split
          (Tree.witness (8) true)
          (Tree.witness (-9 / 16) true)))))

private theorem cover5LLRRLRRLLRLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover5LLRRLRRLLRLLRLTree (by decide +kernel)

private def cover5LLRRLRRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 173) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRLRRLLRLLRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRLRRLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 167) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.witness (-64 / 57) false))
              (Tree.witness (64 / 9) true))
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.witness (-8 / 7) false))
              (Tree.witness (48 / 7) true))))
        (Tree.split
          (Tree.witness (-96 / 83) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 163) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 13) true)
                  (Tree.split
                    (Tree.witness (-96 / 83) false)
                    (Tree.witness (48 / 7) true)))
                (Tree.witness (-8 / 7) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 83) false)
                    (Tree.witness (32 / 5) true))
                  (Tree.split
                    (Tree.witness (13 / 64) false)
                    (Tree.split
                      (Tree.witness (-192 / 161) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (37 / 192) false)
                          (Tree.witness (-64 / 55) false))
                        (Tree.split
                          (Tree.witness (13 / 64) false)
                          (Tree.witness (-48 / 41) false))))))
                (Tree.witness (-192 / 167) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 9) true)
                  (Tree.split
                    (Tree.witness (-192 / 161) false)
                    (Tree.witness (192 / 29) true)))
                (Tree.witness (-64 / 55) false))))))
      (Tree.witness (-96 / 85) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (8) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 83) false)
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 9) true)
                  (Tree.witness (-192 / 161) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (32 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.witness (-32 / 27) false))
              (Tree.witness (96 / 13) true)))))
      (Tree.witness (-192 / 163) false)))

private theorem cover5LLRRLRRLLRLLRRRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRRLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRLRRLLRLLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.witness (192 / 29) true))
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 169) false)
                (Tree.witness (3 / 16) false))))
          (Tree.witness (-19 / 32) true))
        (Tree.witness (-113 / 192) true))
      (Tree.witness (-19 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (37 / 192) false)
                    (Tree.witness (-192 / 167) false))
                  (Tree.witness (64 / 9) true)))
              (Tree.witness (48 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 85) false)
              (Tree.witness (192 / 29) true))
            (Tree.split
              (Tree.witness (-96 / 85) false)
              (Tree.split
                (Tree.witness (-192 / 167) false)
                (Tree.split
                  (Tree.witness (-48 / 41) false)
                  (Tree.witness (32 / 5) true))))))
        (Tree.witness (32 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 7) true)
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.witness (32 / 5) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 29) true)
                    (Tree.witness (-7 / 12) true))
                  (Tree.witness (-37 / 64) true))))
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 29) true)
                      (Tree.split
                        (Tree.witness (3 / 16) false)
                        (Tree.witness (32 / 5) true)))
                    (Tree.witness (-192 / 167) false))
                  (Tree.witness (6) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 31) true)
                      (Tree.witness (17 / 96) false))
                    (Tree.witness (-37 / 64) true))
                  (Tree.split
                    (Tree.witness (32 / 5) true)
                    (Tree.witness (-115 / 192) true)))))))
        (Tree.split
          (Tree.witness (64 / 9) true)
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 5) true)))))))

private theorem cover5LLRRLRRLLRLLRRRRLLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRRLLRLLRRRRLLLTree (by decide +kernel)

private def cover5LLRRLRRLLRLLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (19 / 96) false)
        (Tree.split
          (Tree.witness (3 / 16) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (11 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.split
                      (Tree.witness (32 / 5) true)
                      (Tree.witness (17 / 96) false)))
                  (Tree.witness (192 / 29) true))))
            (Tree.witness (35 / 192) false))
          (Tree.witness (-192 / 163) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 29) true)
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (192 / 31) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 83) false)
              (Tree.witness (6) true))
            (Tree.witness (-192 / 161) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-96 / 83) false))
                  (Tree.split
                    (Tree.witness (3 / 16) false)
                    (Tree.witness (-64 / 55) false)))
                (Tree.witness (11 / 64) false)))
            (Tree.witness (1 / 6) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.witness (192 / 29) true))
            (Tree.witness (31 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 5) true)
                    (Tree.witness (-19 / 32) true))
                  (Tree.witness (32 / 5) true))
                (Tree.witness (-115 / 192) true)))
            (Tree.witness (11 / 64) false))))))

private theorem cover5LLRRLRRLLRLLRRRRLLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRRLLRLLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRLRRLLRLLRRRRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRRLLRLLRRRRLLL) (hr.symm ▸ cover5LLRRLRRLLRLLRRRRLLR)

private def cover5LLRRLRRLLRLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-8 / 7) false)
        (Tree.witness (-37 / 64) true)))
    (Tree.witness (-192 / 163) false))

private theorem cover5LLRRLRRLLRLLRRRRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 cover5LLRRLRRLLRLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRLRRLLRLLRRRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRRLLRLLRRRRLL) (hr.symm ▸ cover5LLRRLRRLLRLLRRRRLR)

private def cover5LLRRLRRLLRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (64 / 9) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (32 / 5) true))))
            (Tree.witness (48 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-59 / 96) true)))))
    (Tree.witness (-115 / 192) true))

private theorem cover5LLRRLRRLLRLLRRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRRLLRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRLRRLLRLLRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRRLLRLLRRRRL) (hr.symm ▸ cover5LLRRLRRLLRLLRRRRR)


private theorem cover5LLRRLRRLLRLLRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRRLLRLLRRRL) (hr.symm ▸ cover5LLRRLRRLLRLLRRRR)


private theorem cover5LLRRLRRLLRLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRRLLRLLRRL) (hr.symm ▸ cover5LLRRLRRLLRLLRRR)


private theorem cover5LLRRLRRLLRLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRRLLRLLRL) (hr.symm ▸ cover5LLRRLRRLLRLLRR)


private theorem cover5LLRRLRRLLRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRRLLRLLL) (hr.symm ▸ cover5LLRRLRRLLRLLR)

private def cover5LLRRLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 17) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (96 / 11) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 32) true)
        (Tree.witness (192 / 23) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 25) true)
              (Tree.split
                (Tree.witness (96 / 13) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 29) true))))
            (Tree.witness (192 / 25) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (96 / 13) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRLRRLLRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover5LLRRLRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRLRRLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRRLLRLL) (hr.symm ▸ cover5LLRRLRRLLRLR)

private def cover5LLRRLRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-35 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 11) true)
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (37 / 192) false)
                    (Tree.witness (-37 / 64) true))
                  (Tree.witness (-113 / 192) true))
                (Tree.witness (64 / 9) true))))
          (Tree.witness (96 / 11) true))
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.witness (96 / 11) true)
            (Tree.witness (-53 / 96) true)))))
    (Tree.split
      (Tree.witness (-29 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.witness (96 / 13) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 11) true)
              (Tree.witness (1 / 6) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 25) true))
              (Tree.witness (1 / 6) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRLRRLLRRLL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover5LLRRLRRLLRRLLTree (by decide +kernel)

private def cover5LLRRLRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (48 / 7) true)
                      (Tree.witness (-109 / 192) true))
                    (Tree.witness (-9 / 16) true))
                  (Tree.witness (-109 / 192) true))))
            (Tree.witness (-55 / 96) true))
          (Tree.witness (-107 / 192) true))
        (Tree.witness (-109 / 192) true)))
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
                        (Tree.split
                          (Tree.witness (-19 / 32) true)
                          (Tree.witness (192 / 29) true))
                        (Tree.witness (1 / 6) false))
                      (Tree.witness (-55 / 96) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 9) true)
                        (Tree.witness (11 / 64) false))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (31 / 192) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRLRRLLRRLR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover5LLRRLRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRLRRLLRRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRRLLRRLL) (hr.symm ▸ cover5LLRRLRRLLRRLR)

private def cover5LLRRLRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (96 / 11) true))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (64 / 9) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-113 / 192) true))

private theorem cover5LLRRLRRLLRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover5LLRRLRRLLRRRTree (by decide +kernel)


private theorem cover5LLRRLRRLLRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRRLLRRL) (hr.symm ▸ cover5LLRRLRRLLRRR)


private theorem cover5LLRRLRRLLR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRRLLRL) (hr.symm ▸ cover5LLRRLRRLLRR)


private theorem cover5LLRRLRRLL : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRRLLL) (hr.symm ▸ cover5LLRRLRRLLR)

public theorem cover5LLRRLRRLL_checked : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := cover5LLRRLRRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLRTree : Tree :=
  (Tree.split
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLR_checked : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (65 / 256), (131 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRLTree : Tree :=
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
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLLLTree : Tree :=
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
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
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLLTree : Tree :=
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
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true)))))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))))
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
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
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
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-1638027 / 6250000) true))))))
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-192 / 149) false)))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-17 / 64) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLLLTree : Tree :=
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
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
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
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.witness (-1638027 / 6250000) true))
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
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true)))))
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
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRLRTree : Tree :=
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-192 / 149) false)))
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true)))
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
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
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
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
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
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-393 / 1024), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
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
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRLLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRLRTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true)))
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
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRLTree : Tree :=
  (Tree.split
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
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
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
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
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
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRRLTree : Tree :=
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
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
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
                (Tree.witness (-60607241 / 100000000) true))))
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
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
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
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (-60607241 / 100000000) true)))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-17 / 64) true))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (133 / 512), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (133 / 512), (67 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (133 / 512), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (295 / 512), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (295 / 512), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (147 / 256), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (147 / 256), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (73 / 128), (37 / 64), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRRL
private def cover7LLRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-43 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.witness (-1 / 4) true))
          (Tree.witness (-1 / 4) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 155) false)
                        (Tree.split
                          (Tree.witness (-15 / 64) true)
                          (Tree.witness (192 / 155) false)))
                      (Tree.witness (-11 / 48) true))
                    (Tree.witness (-47 / 192) true))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-23 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 32) false)
                      (Tree.witness (-47 / 192) true))
                    (Tree.witness (-49 / 192) true))))))
          (Tree.witness (-41 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (-48 / 35) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (175 / 192) false)
                      (Tree.split
                        (Tree.witness (63 / 64) false)
                        (Tree.split
                          (Tree.witness (5 / 48) false)
                          (Tree.witness (23 / 24) false))))
                    (Tree.witness (5 / 48) false))
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (43 / 48) false))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.split
                    (Tree.witness (-32 / 23) false)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 48) true)
                  (Tree.witness (-64 / 45) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 11) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 83) false)
                        (Tree.witness (-7 / 32) true))
                      (Tree.witness (-49 / 192) true)))
                  (Tree.witness (-16 / 11) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.witness (-192 / 133) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 67) false)
                        (Tree.witness (17 / 192) false))
                      (Tree.witness (-64 / 43) false))
                    (Tree.witness (5 / 64) false))
                  (Tree.witness (-96 / 65) false)))))
          (Tree.witness (3 / 32) false))))
    (Tree.witness (19 / 192) false))

private theorem cover7LLRLRRRRRL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover7LLRLRRRRRLTree (by decide +kernel)

private def cover7LLRLRRRRRRTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-3 / 2) false)
                      (Tree.witness (96 / 67) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-32 / 21) false)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-32 / 21) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 125) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 145) false))
              (Tree.witness (-55 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (11 / 192) false))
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
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (-3 / 2) false)))
                        (Tree.witness (13 / 192) false))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-32 / 21) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (7 / 96) false))
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-61 / 192) true)
                            (Tree.witness (-96 / 61) false)))
                        (Tree.witness (11 / 192) false))
                      (Tree.witness (-11 / 32) true))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover7LLRLRRRRRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover7LLRLRRRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRRL) (hr.symm ▸ cover7LLRLRRRRRR)

public theorem cover7LLRLRRRRR_checked : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1)⟩ : Box) := cover7LLRLRRRRR

end CFM.Six.PhaseCover
