module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover5LLRRLLRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1) false)
            (Tree.split
              (Tree.witness (48 / 29) false)
              (Tree.split
                (Tree.witness (96 / 53) false)
                (Tree.split
                  (Tree.witness (-1) false)
                  (Tree.witness (96 / 53) false)))))
          (Tree.witness (-1) false))
        (Tree.split
          (Tree.witness (96 / 53) false)
          (Tree.witness (-1) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 191) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) false)
                  (Tree.witness (192 / 113) false))
                (Tree.split
                  (Tree.witness (-1) false)
                  (Tree.witness (-13 / 24) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) false)
                  (Tree.witness (12 / 7) false))
                (Tree.split
                  (Tree.witness (-192 / 191) false)
                  (Tree.split
                    (Tree.witness (16) true)
                    (Tree.witness (-1) false))))))
          (Tree.witness (-1) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 7) true)
            (Tree.witness (192 / 113) false))
          (Tree.witness (-53 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 5) true)
            (Tree.witness (64 / 35) false))
          (Tree.witness (-1) false))
        (Tree.split
          (Tree.witness (192 / 11) true)
          (Tree.witness (-64 / 61) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 47) false)
                  (Tree.witness (64 / 5) true))
                (Tree.split
                  (Tree.witness (-32 / 31) false)
                  (Tree.witness (96 / 7) true)))
              (Tree.witness (12) true)))
          (Tree.witness (-192 / 191) false))
        (Tree.split
          (Tree.witness (192 / 11) true)
          (Tree.split
            (Tree.witness (192 / 11) true)
            (Tree.witness (-96 / 91) false))))))

private theorem cover5LLRRLLRLLLLLLL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover5LLRRLLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRLLRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 127) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 61) false)
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.split
                  (Tree.witness (17 / 64) false)
                  (Tree.witness (32 / 19) false))))
            (Tree.witness (1 / 4) false))
          (Tree.split
            (Tree.witness (-1) false)
            (Tree.witness (3 / 2) false)))
        (Tree.witness (192 / 121) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 113) false)
          (Tree.witness (-192 / 181) false))
        (Tree.witness (192 / 113) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 19) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (49 / 192) false)
                    (Tree.witness (-48 / 47) false))
                  (Tree.witness (192 / 113) false)))
              (Tree.split
                (Tree.witness (192 / 109) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 107) false)
                    (Tree.witness (-24 / 23) false))
                  (Tree.witness (192 / 109) false))))
            (Tree.witness (64 / 41) false))
          (Tree.witness (-16 / 15) false))
        (Tree.split
          (Tree.witness (12 / 7) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 41) false)
              (Tree.split
                (Tree.witness (12 / 7) false)
                (Tree.split
                  (Tree.witness (-96 / 91) false)
                  (Tree.witness (12 / 7) false))))
            (Tree.witness (96 / 59) false))))))

private theorem cover5LLRRLLRLLLLLLR : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) 4 cover5LLRRLLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRLLRLLLLLL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLLRLLLLLLL) (hr.symm ▸ cover5LLRRLLRLLLLLLR)

private def cover5LLRRLLRLLLLLRTree : Tree :=
  (Tree.witness (-24 / 23) false)

private theorem cover5LLRRLLRLLLLLR : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover5LLRRLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRLLRLLLLL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLLRLLLLLL) (hr.symm ▸ cover5LLRRLLRLLLLLR)

private def cover5LLRRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 115) false)
          (Tree.witness (-13 / 24) true))
        (Tree.witness (192 / 13) true))
      (Tree.witness (192 / 115) false))
    (Tree.split
      (Tree.witness (-35 / 64) true)
      (Tree.split
        (Tree.witness (-113 / 192) true)
        (Tree.split
          (Tree.witness (64 / 43) false)
          (Tree.witness (-7 / 12) true)))))

private theorem cover5LLRRLLRLLLLR : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover5LLRRLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRLLRLLLL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLLRLLLLL) (hr.symm ▸ cover5LLRRLLRLLLLR)

private def cover5LLRRLLRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-101 / 192) true)
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 47) false)
                  (Tree.witness (-13 / 24) true))
                (Tree.witness (-35 / 64) true))))
          (Tree.witness (-1) false))
        (Tree.witness (-35 / 64) true))
      (Tree.witness (-53 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 61) false)
                  (Tree.witness (96 / 7) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 7) true)
                    (Tree.witness (-103 / 192) true))
                  (Tree.witness (64 / 5) true)))
              (Tree.witness (12) true)))
          (Tree.witness (-64 / 63) false))
        (Tree.split
          (Tree.witness (192 / 11) true)
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.witness (192 / 17) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16) true)
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.witness (32 / 3) true)))
          (Tree.witness (-35 / 64) true))
        (Tree.split
          (Tree.witness (192 / 13) true)
          (Tree.witness (-109 / 192) true)))))

private theorem cover5LLRRLLRLLLRLLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover5LLRRLLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRLLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 64) false)
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.witness (49 / 192) false)))
        (Tree.split
          (Tree.witness (192 / 125) false)
          (Tree.witness (-55 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (47 / 192) false)
          (Tree.witness (-37 / 64) true))
        (Tree.witness (-37 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (49 / 192) false)
                  (Tree.split
                    (Tree.witness (49 / 192) false)
                    (Tree.split
                      (Tree.witness (-192 / 185) false)
                      (Tree.witness (47 / 192) false))))
                (Tree.witness (49 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (49 / 192) false)
                    (Tree.witness (-96 / 91) false))
                  (Tree.split
                    (Tree.witness (12) true)
                    (Tree.split
                      (Tree.witness (-192 / 181) false)
                      (Tree.split
                        (Tree.witness (1 / 4) false)
                        (Tree.witness (12 / 7) false)))))
                (Tree.split
                  (Tree.witness (1 / 4) false)
                  (Tree.split
                    (Tree.witness (1 / 4) false)
                    (Tree.split
                      (Tree.witness (-64 / 59) false)
                      (Tree.witness (15 / 64) false))))))
            (Tree.witness (11 / 48) false))
          (Tree.witness (-64 / 59) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 113) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (49 / 192) false)
                    (Tree.witness (-55 / 96) true))
                  (Tree.witness (-55 / 96) true)))
              (Tree.witness (192 / 17) true))
            (Tree.witness (192 / 119) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 181) false)
                  (Tree.witness (192 / 121) false))
                (Tree.witness (-9 / 16) true)))
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 4) false)
                    (Tree.witness (-37 / 64) true))
                  (Tree.witness (64 / 41) false)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (47 / 192) false)
          (Tree.split
            (Tree.witness (-192 / 179) false)
            (Tree.witness (43 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.witness (192 / 19) true))
            (Tree.witness (11 / 48) false))
          (Tree.witness (-37 / 64) true)))))

private theorem cover5LLRRLLRLLLRLLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) 4 cover5LLRRLLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRLLRLLLRLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLLRLLLRLLL) (hr.symm ▸ cover5LLRRLLRLLLRLLR)

private def cover5LLRRLLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 96) true)
    (Tree.split
      (Tree.witness (-37 / 64) true)
      (Tree.witness (-96 / 89) false)))

private theorem cover5LLRRLLRLLLRLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover5LLRRLLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRLLRLLLRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLLRLLLRLL) (hr.symm ▸ cover5LLRRLLRLLLRLR)

private def cover5LLRRLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 16) true)
        (Tree.witness (96 / 7) true))
      (Tree.split
        (Tree.witness (24 / 17) false)
        (Tree.split
          (Tree.witness (48 / 31) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (96 / 61) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-113 / 192) true))

private theorem cover5LLRRLLRLLLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover5LLRRLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRLLRLLLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLLRLLLRL) (hr.symm ▸ cover5LLRRLLRLLLRR)


private theorem cover5LLRRLLRLLL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLRLLLL) (hr.symm ▸ cover5LLRRLLRLLLR)

private def cover5LLRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 25) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 7) true)
                (Tree.split
                  (Tree.witness (96 / 7) true)
                  (Tree.witness (-96 / 89) false)))
              (Tree.witness (64 / 5) true)))
          (Tree.witness (64 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 101) false)
                (Tree.split
                  (Tree.witness (-192 / 173) false)
                  (Tree.witness (48 / 29) false)))
              (Tree.witness (96 / 53) false))
            (Tree.split
              (Tree.split
                (Tree.witness (12 / 7) false)
                (Tree.split
                  (Tree.witness (-192 / 175) false)
                  (Tree.split
                    (Tree.witness (-12 / 11) false)
                    (Tree.split
                      (Tree.witness (192 / 109) false)
                      (Tree.witness (-8 / 7) false)))))
              (Tree.witness (32 / 19) false)))
          (Tree.witness (64 / 33) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 91) false)
          (Tree.split
            (Tree.witness (192 / 101) false)
            (Tree.split
              (Tree.witness (-192 / 89) true)
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.witness (-32 / 29) false))))))
        (Tree.split
          (Tree.witness (-192 / 175) false)
          (Tree.split
            (Tree.witness (-96 / 43) true)
            (Tree.split
              (Tree.witness (-192 / 167) false)
              (Tree.split
                (Tree.witness (64 / 35) false)
                (Tree.witness (-64 / 57) false)))))))
    (Tree.split
      (Tree.witness (16 / 9) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (12) true)
                (Tree.witness (-64 / 61) false))
              (Tree.witness (192 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 5) true)
                (Tree.witness (-96 / 91) false))
              (Tree.witness (12) true)))
          (Tree.witness (64 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 55) false)
                (Tree.witness (-12 / 11) false))
              (Tree.witness (32 / 19) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 59) false)
                (Tree.witness (-12 / 11) false))
              (Tree.witness (192 / 125) false)))
          (Tree.witness (64 / 37) false)))))

private theorem cover5LLRRLLRLLRL : Exterior false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 cover5LLRRLLRLLRLTree (by decide +kernel)

private def cover5LLRRLLRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 7) true)
          (Tree.split
            (Tree.witness (96 / 7) true)
            (Tree.split
              (Tree.witness (-64 / 61) false)
              (Tree.witness (192 / 19) true))))
        (Tree.witness (64 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 5) true)
          (Tree.split
            (Tree.witness (64 / 5) true)
            (Tree.split
              (Tree.witness (-96 / 89) false)
              (Tree.witness (48 / 5) true))))
        (Tree.witness (12) true)))
    (Tree.witness (48 / 5) true))

private theorem cover5LLRRLLRLLRRLLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 cover5LLRRLLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRLLRLLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (-12 / 11) false))
              (Tree.witness (192 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (-192 / 173) false))
              (Tree.witness (192 / 17) true)))
          (Tree.witness (32 / 3) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.witness (12 / 7) false))
            (Tree.witness (43 / 192) false))
          (Tree.split
            (Tree.witness (24 / 13) false)
            (Tree.split
              (Tree.split
                (Tree.witness (43 / 192) false)
                (Tree.split
                  (Tree.witness (192 / 109) false)
                  (Tree.witness (5 / 24) false)))
              (Tree.witness (96 / 53) false)))))
      (Tree.split
        (Tree.witness (-48 / 43) false)
        (Tree.split
          (Tree.witness (-192 / 173) false)
          (Tree.split
            (Tree.witness (-192 / 167) false)
            (Tree.split
              (Tree.witness (-64 / 57) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 169) false)
                  (Tree.split
                    (Tree.witness (43 / 192) false)
                    (Tree.witness (96 / 53) false)))
                (Tree.witness (-192 / 175) false)))))))
    (Tree.split
      (Tree.witness (192 / 113) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 11) false)
              (Tree.witness (32 / 3) true))
            (Tree.split
              (Tree.witness (-32 / 29) false)
              (Tree.witness (32 / 3) true)))
          (Tree.witness (192 / 19) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 173) false)
                    (Tree.witness (48 / 5) true))
                  (Tree.witness (15 / 64) false))
                (Tree.witness (-64 / 59) false))
              (Tree.witness (192 / 121) false)))
          (Tree.split
            (Tree.witness (96 / 55) false)
            (Tree.split
              (Tree.split
                (Tree.witness (8) true)
                (Tree.witness (-48 / 43) false))
              (Tree.witness (192 / 23) true)))))))

private theorem cover5LLRRLLRLLRRLLRLL : Exterior false true false (⟨(-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover5LLRRLLRLLRRLLRLLTree (by decide +kernel)

private def cover5LLRRLLRLLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (7 / 32) false)))
            (Tree.witness (32 / 3) true))
          (Tree.witness (23 / 96) false))
        (Tree.witness (192 / 19) true))
      (Tree.split
        (Tree.witness (5 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 192) false)
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.split
                (Tree.witness (192 / 19) true)
                (Tree.witness (13 / 64) false))))
          (Tree.witness (5 / 24) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 29) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 29) false)
            (Tree.split
              (Tree.witness (192 / 19) true)
              (Tree.witness (-96 / 89) false)))
          (Tree.split
            (Tree.witness (-96 / 85) false)
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.witness (-12 / 11) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 85) false)
          (Tree.witness (41 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 169) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15 / 64) false)
                  (Tree.witness (64 / 7) true))
                (Tree.witness (41 / 192) false))
              (Tree.witness (-32 / 29) false)))
          (Tree.split
            (Tree.witness (43 / 192) false)
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (-48 / 43) false)))))))

private theorem cover5LLRRLLRLLRRLLRLRL : Exterior false true false (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-3 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-3 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover5LLRRLLRLLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRLLRLLRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (43 / 192) false)
            (Tree.witness (32 / 3) true))
          (Tree.witness (7 / 32) false))
        (Tree.witness (192 / 19) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.witness (-7 / 12) true))
            (Tree.witness (32 / 3) true))
          (Tree.witness (-7 / 12) true))
        (Tree.witness (48 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (64 / 7) true))
                (Tree.witness (41 / 192) false))
              (Tree.witness (-192 / 175) false))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 3) true)
                (Tree.witness (15 / 64) false))
              (Tree.witness (-115 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.witness (-29 / 48) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (8) true)
              (Tree.witness (-96 / 85) false))
            (Tree.witness (192 / 23) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 25) true)
              (Tree.witness (-192 / 167) false))
            (Tree.witness (8) true))))))

private theorem cover5LLRRLLRLLRRLLRLRR : Exterior false true false (⟨(-5 / 8), (-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 8), (-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover5LLRRLLRLLRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRLLRLLRRLLRLR : Exterior false true false (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-3 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(-5 / 8), (-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLLRLLRRLLRLRL) (hr.symm ▸ cover5LLRRLLRLLRRLLRLRR)


private theorem cover5LLRRLLRLLRRLLRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-3 / 4), (-5 / 8), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-5 / 8), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLRLLRRLLRLL) (hr.symm ▸ cover5LLRRLLRLLRRLLRLR)

private def cover5LLRRLLRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (2) false)
        (Tree.split
          (Tree.witness (48 / 25) false)
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 17) false)
                  (Tree.witness (-64 / 57) false))
                (Tree.witness (64 / 35) false)))
            (Tree.witness (192 / 97) false))))
      (Tree.witness (192 / 25) true))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 25) true)
        (Tree.split
          (Tree.witness (192 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (8) true)
                    (Tree.split
                      (Tree.witness (41 / 192) false)
                      (Tree.witness (48 / 25) false)))
                  (Tree.witness (-96 / 85) false))
                (Tree.split
                  (Tree.witness (8) true)
                  (Tree.witness (-192 / 167) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 25) true)
                    (Tree.witness (5 / 24) false))
                  (Tree.witness (-8 / 7) false))
                (Tree.split
                  (Tree.witness (8) true)
                  (Tree.witness (-48 / 41) false))))
            (Tree.witness (16 / 9) false))))
      (Tree.witness (8) true)))

private theorem cover5LLRRLLRLLRRLLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 cover5LLRRLLRLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRLLRLLRRLLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLLRLLRRLLRL) (hr.symm ▸ cover5LLRRLLRLLRRLLRR)


private theorem cover5LLRRLLRLLRRLL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLLRLLRRLLL) (hr.symm ▸ cover5LLRRLLRLLRRLLR)

private def cover5LLRRLLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 187) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 5) true)
              (Tree.witness (-16 / 15) false))
            (Tree.witness (-35 / 64) true)))
        (Tree.split
          (Tree.witness (-24 / 23) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.witness (-12 / 11) false))
            (Tree.witness (-37 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.witness (-192 / 85) true))
            (Tree.witness (-64 / 59) false))
          (Tree.split
            (Tree.witness (48 / 5) true)
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.witness (-48 / 43) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.split
                (Tree.witness (-192 / 175) false)
                (Tree.witness (8) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 185) false)
                (Tree.witness (192 / 25) true))
              (Tree.witness (-12 / 11) false)))
          (Tree.split
            (Tree.witness (48 / 5) true)
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.split
                (Tree.witness (-192 / 179) false)
                (Tree.witness (192 / 23) true)))))))
    (Tree.split
      (Tree.witness (-64 / 57) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 83) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 57) false)
                (Tree.witness (192 / 23) true))
              (Tree.split
                (Tree.witness (-8 / 7) false)
                (Tree.witness (192 / 101) false)))
            (Tree.witness (-64 / 57) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 29) false)
                (Tree.split
                  (Tree.witness (-96 / 41) true)
                  (Tree.split
                    (Tree.witness (-16 / 7) true)
                    (Tree.witness (96 / 13) true))))
              (Tree.witness (-192 / 163) false))
            (Tree.witness (-192 / 173) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 25) true)
              (Tree.split
                (Tree.witness (-48 / 41) false)
                (Tree.split
                  (Tree.witness (96 / 53) false)
                  (Tree.witness (192 / 29) true))))
            (Tree.witness (-192 / 169) false))))))

private theorem cover5LLRRLLRLLRRLR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 cover5LLRRLLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRLLRLLRRL : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLLRLLRRLL) (hr.symm ▸ cover5LLRRLLRLLRRLR)

private def cover5LLRRLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 5) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 115) false)
          (Tree.split
            (Tree.split
              (Tree.witness (12) true)
              (Tree.split
                (Tree.witness (12) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 61) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (48 / 5) true))))
            (Tree.witness (192 / 17) true)))
        (Tree.witness (48 / 5) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 5) true)
              (Tree.witness (-109 / 192) true))
            (Tree.witness (12) true))
          (Tree.witness (-9 / 16) true))
        (Tree.witness (48 / 5) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.witness (192 / 19) true))
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.split
                    (Tree.witness (192 / 115) false)
                    (Tree.split
                      (Tree.witness (-192 / 169) false)
                      (Tree.witness (192 / 23) true)))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (64 / 41) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-19 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (8) true)
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.witness (-48 / 41) false)))
            (Tree.witness (8) true))
          (Tree.split
            (Tree.split
              (Tree.witness (8) true)
              (Tree.split
                (Tree.witness (8) true)
                (Tree.witness (-6 / 5) false)))
            (Tree.witness (8) true))))))

private theorem cover5LLRRLLRLLRRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 2 cover5LLRRLLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRLLRLLRR : Exterior false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLLRLLRRL) (hr.symm ▸ cover5LLRRLLRLLRRR)


private theorem cover5LLRRLLRLLR : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLLRLLRL) (hr.symm ▸ cover5LLRRLLRLLRR)


private theorem cover5LLRRLLRLL : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLLRLLL) (hr.symm ▸ cover5LLRRLLRLLR)

public theorem cover5LLRRLLRLL_checked : Exterior false true false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (-1), (0)⟩ : Box) := cover5LLRRLLRLL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (-192 / 149) false)))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.split
                              (Tree.split
                                (Tree.witness (25000000 / 5300587) true)
                                (Tree.witness (15679283 / 100000000) false))
                              (Tree.witness (25000000 / 5300587) true)))
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-192 / 149) false)
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (-1638027 / 6250000) true)
                                    (Tree.witness (-192 / 149) false))
                                  (Tree.witness (25000000 / 5300587) true)))
                              (Tree.witness (25000000 / 5300587) true))
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-50000000 / 38852541) false)
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (15679283 / 100000000) false)
                                    (Tree.witness (-50000000 / 38852541) false))
                                  (Tree.split
                                    (Tree.witness (5 / 32) false)
                                    (Tree.witness (-50000000 / 38852541) false))))
                              (Tree.witness (-1638027 / 6250000) true))))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLRLTree : Tree :=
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
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (25000000 / 5300587) true)))))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-1638027 / 6250000) true))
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLRRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-1638027 / 6250000) true))))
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
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false))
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRLTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRLTree : Tree :=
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
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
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
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))))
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
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRLR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (525 / 2048), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (525 / 2048), (263 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (525 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (525 / 2048), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (1049 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (1049 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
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
                    (Tree.witness (-192 / 149) false))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 149) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false)))))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRRL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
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
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (5 / 32) false)))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRRR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (591 / 1024), (1183 / 2048), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (1183 / 2048), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLR : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (1049 / 2048), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (1049 / 2048), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 = (⟨(-23 / 128), (-367 / 2048), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (5 / 32) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (25000000 / 5300587) true)
                            (Tree.witness (15679283 / 100000000) false)))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (591 / 1024), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRL_checked : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (37 / 64), (131 / 512), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRRLRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-9 / 32) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (32 / 7) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRR_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRR
private def cover5LLRRRRRRRLRLLLRLRLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-61 / 96) true)))
          (Tree.witness (-96 / 73) false))
        (Tree.witness (-50000000 / 38852541) false)))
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-60607241 / 100000000) true)
                                (Tree.witness (-9 / 32) true))
                              (Tree.split
                                (Tree.witness (-60607241 / 100000000) true)
                                (Tree.witness (-1638027 / 6250000) true)))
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
                                (Tree.witness (-1638027 / 6250000) true))
                              (Tree.witness (-96 / 73) false))
                            (Tree.witness (-48 / 37) false))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-121 / 192) true)
                              (Tree.split
                                (Tree.witness (15679283 / 100000000) false)
                                (Tree.split
                                  (Tree.witness (-64 / 49) false)
                                  (Tree.witness (-60607241 / 100000000) true))))
                            (Tree.witness (-60607241 / 100000000) true)))
                        (Tree.witness (-5 / 8) true))))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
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
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-192 / 149) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-121 / 192) true))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (9 / 16), (5 / 8), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRLL
private def cover5LLRRRRRRRLRLLLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.split
                        (Tree.witness (-29 / 96) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (-21 / 64) true))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-7 / 24) true)
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (-31 / 96) true))))))
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.split
                        (Tree.witness (-19 / 64) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (-29 / 96) true)
                                (Tree.witness (-61 / 96) true))
                              (Tree.witness (-41 / 64) true))
                            (Tree.witness (-61 / 192) true))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-55 / 192) true)
                              (Tree.split
                                (Tree.witness (-19 / 64) true)
                                (Tree.witness (-125 / 192) true)))
                            (Tree.witness (-5 / 16) true))))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-55 / 192) true)
                              (Tree.split
                                (Tree.witness (-19 / 64) true)
                                (Tree.witness (-41 / 64) true)))
                            (Tree.witness (-59 / 192) true))
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-55 / 192) true)
                              (Tree.split
                                (Tree.witness (-19 / 64) true)
                                (Tree.split
                                  (Tree.witness (-7 / 24) true)
                                  (Tree.witness (-21 / 32) true))))
                            (Tree.witness (-1638027 / 6250000) true))))))
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRRRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRRRL
private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 47) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (-7 / 24) true))
                  (Tree.witness (-64 / 47) false))
                (Tree.witness (-4 / 3) false))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-192 / 143) false)))))
        (Tree.witness (-64 / 47) false))
      (Tree.witness (-192 / 145) false)))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-4 / 3) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-21 / 32) true))))
          (Tree.split
            (Tree.witness (-21 / 32) true)
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-125 / 192) true)))))
        (Tree.witness (-4 / 3) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.witness (-2 / 3) true))))
        (Tree.witness (-43 / 64) true))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-29 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-192 / 143) false))))
            (Tree.witness (-5 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-192 / 143) false))))
            (Tree.witness (-59 / 192) true)))
        (Tree.witness (-96 / 71) false)))
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-21 / 32) true)
                      (Tree.witness (-29 / 96) true))
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.witness (-29 / 96) true)))
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.split
                      (Tree.witness (-2 / 3) true)
                      (Tree.witness (-19 / 64) true)))))
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-125 / 192) true)))
            (Tree.witness (-59 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-64 / 47) false)))
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-2 / 3) true)
                      (Tree.witness (-29 / 96) true))
                    (Tree.split
                      (Tree.witness (-2 / 3) true)
                      (Tree.witness (-29 / 96) true)))
                  (Tree.witness (-127 / 192) true))))
            (Tree.witness (-59 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-29 / 96) true))
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.witness (-29 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-4 / 3) false)
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-2 / 3) true)))
            (Tree.witness (-64 / 47) false))
          (Tree.witness (-2 / 3) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.witness (-192 / 143) false)))
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-96 / 71) false)))
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-21 / 32) true))))
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.witness (-19 / 64) true))
                      (Tree.witness (-64 / 47) false)))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (-19 / 64) true)))))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLRTree : Tree :=
  (Tree.witness (-96 / 71) false)

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 47) false)
    (Tree.witness (-65 / 96) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-7 / 24) true)))
                (Tree.witness (-96 / 71) false))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-127 / 192) true))))
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (48 / 11) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (-7 / 24) true)))
                (Tree.witness (-192 / 143) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (64 / 15) true)))
                (Tree.witness (-21 / 32) true))))
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (96 / 23) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-21 / 32) true)))))
        (Tree.witness (-96 / 71) false)))
    (Tree.split
      (Tree.witness (64 / 15) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 64) true)
          (Tree.witness (64 / 15) true))
        (Tree.witness (-48 / 35) false))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-127 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-2 / 3) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-29 / 96) true)))))
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (-29 / 96) true)))
                (Tree.witness (-21 / 32) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-127 / 192) true)))
        (Tree.split
          (Tree.witness (-43 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-31 / 48) true))
              (Tree.witness (-125 / 192) true))
            (Tree.witness (-21 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.witness (-43 / 64) true)
          (Tree.witness (64 / 15) true)))
      (Tree.witness (-2 / 3) true)))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 143) false)
    (Tree.witness (-43 / 64) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.split
                      (Tree.witness (-96 / 71) false)
                      (Tree.split
                        (Tree.witness (-64 / 47) false)
                        (Tree.witness (-21 / 32) true))))
                  (Tree.witness (-64 / 47) false))
                (Tree.witness (-192 / 143) false))))
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (-29 / 96) true))
                  (Tree.witness (-55 / 192) true))))))
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.witness (-55 / 192) true)))
      (Tree.witness (-96 / 71) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-43 / 64) true)))
          (Tree.witness (64 / 15) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-2 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-96 / 71) false))
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (-64 / 47) false)))
              (Tree.witness (64 / 15) true)))))
      (Tree.witness (-64 / 47) false)))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-7 / 24) true)))
          (Tree.witness (-96 / 71) false))
        (Tree.witness (-125 / 192) true))
      (Tree.witness (-127 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-29 / 96) true)))))
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.witness (-29 / 96) true)))
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-19 / 64) true)))))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLLL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (25 / 32), (51 / 64), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (25 / 32), (51 / 64), (13 / 32), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 47) false)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.witness (-7 / 24) true)))
          (Tree.witness (-96 / 71) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-2 / 3) true)))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (-127 / 192) true))))
          (Tree.witness (-2 / 3) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-55 / 192) true)))
          (Tree.witness (-43 / 64) true))
        (Tree.witness (-43 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-29 / 96) true))
            (Tree.witness (-55 / 192) true))))
      (Tree.split
        (Tree.witness (-19 / 64) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.witness (-19 / 64) true))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-19 / 64) true)))))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (51 / 64), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (51 / 64), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 3 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (25 / 32), (51 / 64), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 3 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (51 / 64), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-2 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 47) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.witness (-19 / 64) true))
              (Tree.witness (-64 / 47) false))
            (Tree.witness (-127 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-2 / 3) true))
          (Tree.witness (-2 / 3) true))))
    (Tree.split
      (Tree.witness (-2 / 3) true)
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.witness (-127 / 192) true))
          (Tree.witness (-127 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (41 / 64), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (41 / 64), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (41 / 64), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (41 / 64), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-43 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.witness (64 / 15) true))))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-43 / 64) true))))
      (Tree.split
        (Tree.witness (-43 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (64 / 15) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.witness (-2 / 3) true))
                      (Tree.witness (-2 / 3) true)))
                  (Tree.witness (-7 / 24) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-2 / 3) true))))
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-127 / 192) true))))))
            (Tree.witness (96 / 23) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.witness (96 / 23) true))
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.witness (-55 / 192) true)))
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-2 / 3) true)))))
    (Tree.witness (-21 / 32) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-17 / 64), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-17 / 64), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.witness (-2 / 3) true)))
    (Tree.witness (-96 / 71) false))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 16) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (48 / 11) true)))
          (Tree.witness (-21 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (-192 / 139) false)))))
          (Tree.witness (-31 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.witness (-31 / 96) true))
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.witness (-61 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLRRLTree : Tree :=
  (Tree.witness (-59 / 192) true)

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRRLRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-2 / 3) true))
                  (Tree.witness (-2 / 3) true)))
              (Tree.witness (-59 / 192) true))))))
    (Tree.witness (-21 / 64) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 35) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-64 / 47) false))
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (96 / 23) true)))
              (Tree.witness (-59 / 192) true)))))
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (-59 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-127 / 192) true)
                        (Tree.witness (-59 / 192) true))
                      (Tree.split
                        (Tree.witness (-127 / 192) true)
                        (Tree.witness (-59 / 192) true))))
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.witness (-2 / 3) true)
                        (Tree.witness (-59 / 192) true)))
                    (Tree.witness (-127 / 192) true))
                  (Tree.witness (-127 / 192) true)))
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (-59 / 192) true))
                      (Tree.witness (-48 / 35) false)))
                  (Tree.split
                    (Tree.witness (96 / 23) true)
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.witness (96 / 23) true)))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.witness (-21 / 32) true)
                      (Tree.split
                        (Tree.witness (-43 / 64) true)
                        (Tree.witness (-29 / 96) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.split
                        (Tree.witness (-65 / 96) true)
                        (Tree.witness (-7 / 24) true)))
                    (Tree.witness (-43 / 64) true))))
              (Tree.witness (-29 / 96) true))))))
    (Tree.witness (-31 / 96) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (25 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (25 / 32), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRLR)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.witness (-192 / 143) false))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.witness (-19 / 64) true)))
          (Tree.witness (-96 / 71) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-2 / 3) true)))
              (Tree.witness (-31 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-61 / 192) true))
            (Tree.witness (-48 / 35) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (64 / 15) true))
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-127 / 192) true)))))
          (Tree.witness (-21 / 32) true))))
    (Tree.witness (-61 / 192) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (25 / 32), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (25 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.witness (-19 / 64) true))
            (Tree.witness (-48 / 35) false))
          (Tree.witness (-192 / 143) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 71) false)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-127 / 192) true)))
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.witness (-48 / 35) false)
              (Tree.witness (-61 / 192) true)))
          (Tree.witness (-64 / 47) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (96 / 23) true))
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-125 / 192) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 47) false)
                (Tree.witness (-43 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-64 / 47) false)))
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-2 / 3) true))))))
          (Tree.witness (-48 / 35) false))))
    (Tree.witness (-5 / 16) true))

private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (25 / 32), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (25 / 32), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (25 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (25 / 32), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (21 / 32), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (21 / 32), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRRLRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRRLRRRLLR)

public theorem cover5LLRRRRRRRLRLLRRLRRLRRRLL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 16), (-1 / 4), (5 / 8), (11 / 16), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRRLRRRLL

end CFM.Six.PhaseCover
