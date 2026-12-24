module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2LLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 23) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-4) true)
          (Tree.witness (-192 / 37) true))
        (Tree.witness (-32 / 7) true)))
    (Tree.split
      (Tree.witness (-96 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 49) true)
              (Tree.witness (64 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 47) true)
                (Tree.split
                  (Tree.witness (96 / 55) false)
                  (Tree.witness (-96 / 23) true)))
              (Tree.split
                (Tree.witness (-96 / 61) false)
                (Tree.witness (64 / 37) false))))
          (Tree.split
            (Tree.witness (-96 / 17) true)
            (Tree.split
              (Tree.witness (-192 / 35) true)
              (Tree.split
                (Tree.witness (-64 / 11) true)
                (Tree.witness (32 / 21) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 43) true)
            (Tree.witness (-12 / 7) false))
          (Tree.witness (-192 / 37) true)))))

private theorem cover2LLRLLL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover2LLRLLLTree (by decide +kernel)

private def cover2LLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 17) true)
          (Tree.split
            (Tree.witness (23 / 48) false)
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.witness (15 / 32) false))))
        (Tree.split
          (Tree.witness (-192 / 41) true)
          (Tree.witness (85 / 192) false)))
      (Tree.witness (-192 / 41) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 64) false)
                (Tree.witness (-192 / 115) false))
              (Tree.witness (5 / 12) false)))
          (Tree.witness (25 / 64) false))
        (Tree.witness (67 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 64) false)
              (Tree.split
                (Tree.witness (35 / 96) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (13 / 32) false))))
            (Tree.witness (-16 / 9) false)))
        (Tree.split
          (Tree.witness (-96 / 19) true)
          (Tree.split
            (Tree.witness (73 / 192) false)
            (Tree.split
              (Tree.witness (-192 / 37) true)
              (Tree.witness (77 / 192) false)))))))

private theorem cover2LLRLLRL : Exterior true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover2LLRLLRLTree (by decide +kernel)

private def cover2LLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 41) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 19) true)
            (Tree.split
              (Tree.witness (-16 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 61) false)
                  (Tree.witness (-192 / 29) true))
                (Tree.witness (-12 / 7) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 7) true)
                  (Tree.witness (25 / 64) false))
                (Tree.witness (-24 / 5) true))
              (Tree.witness (83 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 61) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (-48 / 31) false)
                  (Tree.split
                    (Tree.witness (-32 / 19) false)
                    (Tree.split
                      (Tree.witness (-16 / 3) true)
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.split
                (Tree.witness (85 / 192) false)
                (Tree.witness (-96 / 55) false))))))
      (Tree.split
        (Tree.witness (-192 / 119) false)
        (Tree.witness (-64 / 11) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-8 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 121) false)
                  (Tree.witness (73 / 192) false))
                (Tree.witness (-64 / 39) false)))
            (Tree.witness (-192 / 119) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.split
                (Tree.witness (3 / 8) false)
                (Tree.witness (-192 / 113) false)))
            (Tree.witness (-192 / 115) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 12) false)
            (Tree.split
              (Tree.split
                (Tree.witness (83 / 192) false)
                (Tree.split
                  (Tree.witness (-192 / 119) false)
                  (Tree.witness (-32 / 5) true)))
              (Tree.split
                (Tree.witness (19 / 48) false)
                (Tree.split
                  (Tree.witness (-192 / 113) false)
                  (Tree.witness (73 / 192) false)))))
          (Tree.split
            (Tree.witness (23 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.witness (-24 / 13) false))
              (Tree.witness (77 / 192) false)))))
      (Tree.split
        (Tree.witness (-192 / 113) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 3) true)
            (Tree.witness (-64 / 35) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 101) false)
              (Tree.split
                (Tree.witness (19 / 48) false)
                (Tree.witness (-192 / 103) false)))
            (Tree.witness (-96 / 53) false))))))

private theorem cover2LLRLLRR : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover2LLRLLRRTree (by decide +kernel)


private theorem cover2LLRLLR : Exterior true false true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover2LLRLLRL) (hr.symm ▸ cover2LLRLLRR)


private theorem cover2LLRLL : Exterior true false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2LLRLLL) (hr.symm ▸ cover2LLRLLR)

private def cover2LLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 13) true)
                  (Tree.witness (-1 / 64) true))
                (Tree.witness (-24 / 5) true))
              (Tree.witness (-7 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 13) true)
                  (Tree.split
                    (Tree.witness (-192 / 37) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-5 / 192) true))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (-24 / 5) true))
              (Tree.split
                (Tree.witness (-1 / 192) true)
                (Tree.witness (-64 / 11) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (59 / 192) false)
                (Tree.split
                  (Tree.witness (-192 / 35) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 32) true)
                      (Tree.witness (-96 / 17) true))
                    (Tree.witness (9 / 32) false))))
              (Tree.witness (-5 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-16 / 3) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (-192 / 37) true)
                  (Tree.split
                    (Tree.witness (-16 / 3) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (13 / 48) false))
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.witness (7 / 24) false)))))
      (Tree.witness (-192 / 29) true))
    (Tree.split
      (Tree.witness (21 / 64) false)
      (Tree.split
        (Tree.witness (-6) true)
        (Tree.split
          (Tree.witness (-8) true)
          (Tree.split
            (Tree.witness (55 / 192) false)
            (Tree.witness (-64 / 7) true))))))

private theorem cover2LLRLRLL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover2LLRLRLLTree (by decide +kernel)

private def cover2LLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 35) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-192 / 35) true))
              (Tree.witness (-192 / 25) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 25) true))
              (Tree.witness (-48 / 5) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-96 / 17) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 25) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-192 / 25) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-48 / 5) true))))))
      (Tree.witness (-96 / 13) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 3) true)
        (Tree.split
          (Tree.witness (-64 / 5) true)
          (Tree.split
            (Tree.witness (55 / 192) false)
            (Tree.witness (-96 / 5) true))))
      (Tree.witness (-48 / 5) true)))

private theorem cover2LLRLRLR : Exterior true false true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover2LLRLRLRTree (by decide +kernel)


private theorem cover2LLRLRL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2LLRLRLL) (hr.symm ▸ cover2LLRLRLR)

private def cover2LLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (35 / 96) false)
        (Tree.witness (7 / 24) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 96) false)
                (Tree.witness (-96 / 17) true))
              (Tree.witness (21 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 5) true)
                  (Tree.witness (29 / 96) false))
                (Tree.witness (-192 / 35) true))
              (Tree.split
                (Tree.witness (29 / 96) false)
                (Tree.witness (-6) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 64) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.split
                    (Tree.witness (-192 / 35) true)
                    (Tree.witness (192 / 43) false))))
              (Tree.split
                (Tree.witness (25 / 96) false)
                (Tree.witness (-96 / 13) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 11) true)
                  (Tree.split
                    (Tree.witness (-6) true)
                    (Tree.witness (17 / 64) false)))
                (Tree.witness (-64 / 11) true))
              (Tree.split
                (Tree.witness (13 / 48) false)
                (Tree.witness (-192 / 29) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 4) false)
                (Tree.witness (32 / 7) false))
              (Tree.witness (1 / 4) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 11) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) false)
                      (Tree.witness (-48 / 7) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (25000000 / 5300587) false))
                        (Tree.witness (47 / 192) false))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25 / 96) false)))
                    (Tree.witness (23 / 96) false))))
              (Tree.witness (17 / 64) false))))))
    (Tree.split
      (Tree.witness (55 / 192) false)
      (Tree.split
        (Tree.witness (35 / 96) false)
        (Tree.witness (17 / 64) false))))

private theorem cover2LLRLRRL : Exterior true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 cover2LLRLRRLTree (by decide +kernel)

private def cover2LLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 35) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-6) true))
          (Tree.witness (17 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-64 / 11) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 29) true)
                (Tree.witness (23 / 64) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-192 / 23) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 3) true)
                (Tree.witness (-115 / 192) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (5 / 16) false))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 23) true)
                (Tree.witness (17 / 48) false))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (7 / 24) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover2LLRLRRRLL : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover2LLRLRRRLLTree (by decide +kernel)

private def cover2LLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 29) true)
      (Tree.split
        (Tree.witness (-96 / 13) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 5) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-48 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 9) true)
              (Tree.split
                (Tree.witness (-96 / 13) true)
                (Tree.split
                  (Tree.witness (5 / 16) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-64 / 9) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 31) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-192 / 31) true))
          (Tree.witness (-192 / 23) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-8) true))
          (Tree.witness (-192 / 17) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-64 / 9) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (25 / 96) false)
            (Tree.witness (-64 / 7) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-96 / 11) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover2LLRLRRRLR : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover2LLRLRRRLRTree (by decide +kernel)


private theorem cover2LLRLRRRL : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2LLRLRRRLL) (hr.symm ▸ cover2LLRLRRRLR)

private def cover2LLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (35 / 96) false)
      (Tree.witness (19 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 23) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 64) false)
              (Tree.witness (-48 / 7) true))
            (Tree.witness (59 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 95) false)
                (Tree.witness (59 / 192) false))
              (Tree.witness (-8) true))
            (Tree.split
              (Tree.witness (5 / 16) false)
              (Tree.witness (-64 / 7) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.witness (25 / 96) false))
          (Tree.witness (-192 / 13) true))
        (Tree.split
          (Tree.witness (49 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 48) false)
              (Tree.witness (-64 / 5) true))
            (Tree.witness (17 / 64) false))))))

private theorem cover2LLRLRRRR : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) 3 cover2LLRLRRRRTree (by decide +kernel)


private theorem cover2LLRLRRR : Exterior true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2LLRLRRRL) (hr.symm ▸ cover2LLRLRRRR)


private theorem cover2LLRLRR : Exterior true false true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2LLRLRRL) (hr.symm ▸ cover2LLRLRRR)


private theorem cover2LLRLR : Exterior true false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2LLRLRL) (hr.symm ▸ cover2LLRLRR)


private theorem cover2LLRL : Exterior true false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover2LLRLL) (hr.symm ▸ cover2LLRLR)

private def cover2LLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 41) true)
        (Tree.split
          (Tree.witness (-5 / 16) true)
          (Tree.witness (-16 / 3) true)))
      (Tree.split
        (Tree.witness (-96 / 17) true)
        (Tree.split
          (Tree.witness (-5 / 16) true)
          (Tree.witness (-32 / 5) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 37) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-6) true)
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 35) true)
                  (Tree.witness (113 / 192) false))
                (Tree.witness (-8) true))))
          (Tree.witness (-64 / 11) true)))
      (Tree.split
        (Tree.witness (-64 / 9) true)
        (Tree.witness (-64 / 5) true))))

private theorem cover2LLRRLL : Exterior true false true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover2LLRRLLTree (by decide +kernel)

private def cover2LLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 19) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-96 / 55) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (-96 / 17) true))
        (Tree.witness (-67 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (-64 / 11) true)
            (Tree.split
              (Tree.witness (7 / 16) false)
              (Tree.witness (-32 / 15) false))))
        (Tree.witness (-11 / 32) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 35) false)
          (Tree.witness (-32 / 5) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (113 / 192) false)
                    (Tree.witness (-21 / 64) true))
                  (Tree.witness (-65 / 192) true))
                (Tree.split
                  (Tree.witness (-16 / 9) false)
                  (Tree.witness (13 / 24) false))))
            (Tree.split
              (Tree.witness (-23 / 64) true)
              (Tree.split
                (Tree.witness (-21 / 64) true)
                (Tree.witness (-32 / 17) false))))
          (Tree.split
            (Tree.witness (-48 / 7) true)
            (Tree.witness (-71 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 25) false)
          (Tree.witness (-64 / 31) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 53) false)
                  (Tree.split
                    (Tree.witness (53 / 96) false)
                    (Tree.witness (-65 / 192) true)))
                (Tree.witness (-29 / 96) true)))
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.witness (-64 / 33) false)
                (Tree.witness (-61 / 192) true))))
          (Tree.split
            (Tree.witness (-48 / 5) true)
            (Tree.split
              (Tree.witness (-25 / 64) true)
              (Tree.witness (-96 / 47) false)))))))

private theorem cover2LLRRLR : Exterior true false true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover2LLRRLRTree (by decide +kernel)


private theorem cover2LLRRL : Exterior true false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover2LLRRLL) (hr.symm ▸ cover2LLRRLR)

private def cover2LLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 9) true)
            (Tree.split
              (Tree.witness (-192 / 25) true)
              (Tree.witness (48 / 11) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 24) true)
                  (Tree.witness (-64 / 7) true))
                (Tree.witness (-96 / 11) true)))
            (Tree.witness (192 / 47) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 23) true)
            (Tree.split
              (Tree.witness (-96 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) false)
                  (Tree.witness (25 / 96) false))
                (Tree.witness (-192 / 17) true))))
          (Tree.witness (-192 / 13) true)))
      (Tree.witness (-12) true)))

private theorem cover2LLRRR : Exterior true false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover2LLRRRTree (by decide +kernel)


private theorem cover2LLRR : Exterior true false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover2LLRRL) (hr.symm ▸ cover2LLRRR)


private theorem cover2LLR : Exterior true false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover2LLRL) (hr.symm ▸ cover2LLRR)

public theorem cover2LLR_checked : Exterior true false true (⟨(-1), (0), (-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover2LLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLRTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLR_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLL
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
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
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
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
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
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
                                (Tree.witness (15679283 / 100000000) false))
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (25000000 / 5300587) true))))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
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
                                  (Tree.split
                                    (Tree.split
                                      (Tree.split
                                        (Tree.witness (25000000 / 5300587) true)
                                        (Tree.split
                                          (Tree.witness (25000000 / 5300587) true)
                                          (Tree.witness (15679283 / 100000000) false)))
                                      (Tree.witness (25000000 / 5300587) true))
                                    (Tree.witness (15679283 / 100000000) false)))
                                (Tree.witness (15679283 / 100000000) false)))
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.split
                                (Tree.witness (25000000 / 5300587) true)
                                (Tree.witness (15679283 / 100000000) false))))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLRTree : Tree :=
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
                                  (Tree.witness (-60607241 / 100000000) true)
                                  (Tree.split
                                    (Tree.witness (15679283 / 100000000) false)
                                    (Tree.split
                                      (Tree.split
                                        (Tree.split
                                          (Tree.witness (15679283 / 100000000) false)
                                          (Tree.witness (-60607241 / 100000000) true))
                                        (Tree.witness (-60607241 / 100000000) true))
                                      (Tree.witness (15679283 / 100000000) false))))
                                (Tree.witness (-60607241 / 100000000) true))
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (-60607241 / 100000000) true)))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (15679283 / 100000000) false))))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLRLTree : Tree :=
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
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLRL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-192 / 149) false))
                      (Tree.witness (-50000000 / 38852541) false)))))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true)))
                      (Tree.witness (-192 / 149) false)))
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
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))))))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLRR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (263 / 512), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (263 / 512), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 = (⟨(-23 / 128), (-91 / 512), (-197 / 512), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (15679283 / 100000000) false)))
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
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (67 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (149 / 256), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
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
                    (Tree.witness (192 / 41) true)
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
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-60607241 / 100000000) true)
                                  (Tree.witness (-1638027 / 6250000) true))
                                (Tree.split
                                  (Tree.witness (-39 / 64) true)
                                  (Tree.witness (-1638027 / 6250000) true))))
                            (Tree.witness (192 / 41) true)))
                        (Tree.witness (-1638027 / 6250000) true))))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLLLTree : Tree :=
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
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-192 / 149) false))))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLLRTree : Tree :=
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-39 / 64) true)
                            (Tree.split
                              (Tree.witness (-39 / 64) true)
                              (Tree.witness (-1638027 / 6250000) true))))
                        (Tree.witness (192 / 41) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-39 / 64) true))
                        (Tree.witness (-39 / 64) true)))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (-39 / 64) true)))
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
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRRTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (5 / 32) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRLTree : Tree :=
  (Tree.witness (192 / 41) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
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
                        (Tree.witness (5 / 32) false)
                        (Tree.witness (192 / 41) true))))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 32) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (192 / 41) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (192 / 41) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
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
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (192 / 41) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-192 / 149) false))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (192 / 41) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))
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
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (192 / 41) true))
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (192 / 41) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (137 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (137 / 512), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (151 / 256), (303 / 512), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (303 / 512), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (265 / 512), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (265 / 512), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-193 / 512), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-91 / 512), (-45 / 256), (-193 / 512), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-23 / 128), (-91 / 512), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-91 / 512), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (151 / 256), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (151 / 256), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (33 / 64), (133 / 256), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRRRRLRLLRL
private def cover5LLRRRRRRRLRLLLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-19 / 64) true)
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-192 / 143) false))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (32 / 7) true)))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (-59 / 192) true))
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-29 / 96) true))))
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-29 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRRL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (5 / 8), (3 / 4), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRRL
private def cover5LLRRRRRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-48 / 37) false)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLRL_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLRL
private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25 / 192) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 192) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (48 / 11) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.split
                          (Tree.witness (-53 / 192) true)
                          (Tree.split
                            (Tree.witness (48 / 11) true)
                            (Tree.split
                              (Tree.witness (13 / 96) false)
                              (Tree.witness (-9 / 32) true)))))
                      (Tree.witness (13 / 96) false))
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (25 / 192) false))
                    (Tree.witness (48 / 11) true))))))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.split
                        (Tree.witness (13 / 96) false)
                        (Tree.witness (48 / 11) true)))
                    (Tree.witness (-53 / 192) true))
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 192) false)
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (25 / 192) false)))
                  (Tree.witness (25 / 192) false)))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (25 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 192) false)
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (25 / 192) false)))
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (48 / 11) true))
                  (Tree.witness (25 / 192) false))))
            (Tree.witness (1 / 8) false))
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-9 / 32) true))))))
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.witness (-9 / 32) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLRTree : Tree :=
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
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25 / 192) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (25 / 192) false))))
                (Tree.witness (1 / 8) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (1 / 8) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (-192 / 143) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-21 / 32) true)))
                  (Tree.witness (-7 / 24) true))
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 96) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-53 / 192) true)))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.witness (-7 / 24) true))
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-192 / 143) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (-192 / 143) false))))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (-9 / 32) true))
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (-192 / 143) false))))
          (Tree.witness (-55 / 192) true)))
      (Tree.witness (-96 / 71) false))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (48 / 11) true)))
                (Tree.witness (-192 / 143) false))
              (Tree.witness (48 / 11) true)))
          (Tree.witness (64 / 15) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 48) true)
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-192 / 143) false))
              (Tree.witness (48 / 11) true))))
        (Tree.witness (-96 / 71) false))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-9 / 32) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-53 / 192) true))
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-125 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.witness (13 / 96) false))
              (Tree.witness (-21 / 32) true))
            (Tree.witness (-21 / 32) true)))
        (Tree.witness (-9 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.witness (-53 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.witness (13 / 96) false))
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-21 / 32) true))))))
          (Tree.witness (13 / 96) false))
        (Tree.witness (-9 / 32) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-125 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-192 / 143) false)))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.witness (-125 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.witness (-127 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-192 / 143) false)))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-21 / 32) true)))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLRL : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-37 / 128), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-37 / 128), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-21 / 32) true)
        (Tree.witness (64 / 15) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (13 / 96) false))
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-127 / 192) true))
          (Tree.witness (-127 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-55 / 192) true))))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.witness (-9 / 32) true))))
            (Tree.witness (48 / 11) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-2 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (-21 / 32) true))
            (Tree.witness (-21 / 32) true))
          (Tree.witness (-127 / 192) true)))
      (Tree.split
        (Tree.witness (-2 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-9 / 32) true)))
              (Tree.witness (-21 / 32) true))
            (Tree.witness (-21 / 32) true))
          (Tree.witness (-21 / 32) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLRR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-37 / 128), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-37 / 128), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) := by
  have hl : left (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) 1 = (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-37 / 128), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) 1 = (⟨(-19 / 128), (-9 / 64), (-37 / 128), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (48 / 11) true)))
            (Tree.witness (-19 / 64) true)))))
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (48 / 11) true)))
            (Tree.witness (-7 / 24) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (64 / 15) true))
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (64 / 15) true)))
            (Tree.witness (-7 / 24) true))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (25 / 64), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (25 / 64), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (13 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (13 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (25 / 64), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (13 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-192 / 143) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-192 / 143) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (64 / 15) true))
                  (Tree.witness (13 / 96) false))
                (Tree.witness (-192 / 143) false))
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-21 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (48 / 11) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.witness (13 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-9 / 32) true))))))))
      (Tree.witness (-192 / 143) false)))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.witness (-9 / 32) true))
        (Tree.witness (13 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 71) false)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-125 / 192) true)))))
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.witness (-53 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (-21 / 32) true)))))
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-53 / 192) true))
                  (Tree.witness (25 / 192) false))))
            (Tree.witness (25 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-9 / 32) true))
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-9 / 32) true)))
                (Tree.witness (-192 / 143) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.split
                      (Tree.witness (-96 / 71) false)
                      (Tree.witness (-21 / 32) true))))
                (Tree.witness (-127 / 192) true)))
            (Tree.witness (-125 / 192) true)))
        (Tree.split
          (Tree.witness (-127 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 71) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.split
                      (Tree.witness (-96 / 71) false)
                      (Tree.witness (-21 / 32) true)))
                  (Tree.witness (13 / 96) false))
                (Tree.witness (-21 / 32) true)))
            (Tree.witness (13 / 96) false))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-9 / 32) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.witness (-53 / 192) true))))
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-55 / 192) true))
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-55 / 192) true))))))
            (Tree.witness (-7 / 24) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-127 / 192) true)
                      (Tree.witness (-55 / 192) true))
                    (Tree.witness (-53 / 192) true)))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (25 / 64), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (25 / 64), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (25 / 64), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-96 / 71) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-4 / 3) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-7 / 24) true)))
            (Tree.witness (-192 / 143) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-19 / 64) true))
              (Tree.witness (-96 / 71) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 15) true)
                        (Tree.witness (-9 / 32) true))
                      (Tree.witness (-125 / 192) true))
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-55 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-125 / 192) true)))
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-21 / 32) true)))))))))
    (Tree.split
      (Tree.witness (-192 / 143) false)
      (Tree.split
        (Tree.witness (-64 / 47) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-192 / 143) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-21 / 32) true))
                    (Tree.witness (-21 / 32) true)))
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-21 / 32) true)))
                (Tree.witness (-55 / 192) true)))
            (Tree.witness (-96 / 71) false))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (-55 / 192) true)))))
          (Tree.witness (25 / 192) false))
        (Tree.witness (-19 / 64) true))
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
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-53 / 192) true))
              (Tree.witness (-4 / 3) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-127 / 192) true)))
          (Tree.witness (-31 / 48) true))
        (Tree.witness (-55 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-4 / 3) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.witness (-9 / 32) true))
                (Tree.witness (25 / 192) false))
              (Tree.witness (-21 / 32) true)))
          (Tree.witness (25 / 192) false))
        (Tree.witness (-55 / 192) true))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-125 / 192) true)))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-21 / 32) true))))
            (Tree.witness (13 / 96) false))
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-127 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-125 / 192) true)
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-127 / 192) true))
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-127 / 192) true))))
          (Tree.witness (-2 / 3) true)))
      (Tree.witness (-125 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (64 / 15) true)))
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-7 / 24) true)))))
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-127 / 192) true)))
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (-55 / 192) true)))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRLL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (13 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25 / 192) false)
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.witness (-127 / 192) true)))
      (Tree.witness (1 / 8) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.witness (-53 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.witness (-53 / 192) true))
                    (Tree.witness (-127 / 192) true)))
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-21 / 32) true)))
                (Tree.witness (25 / 192) false))
              (Tree.witness (-7 / 24) true)))))
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.witness (13 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-55 / 192) true))
            (Tree.witness (25 / 192) false))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (49 / 64), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (49 / 64), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-127 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-19 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-7 / 24) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-21 / 32) true)))
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-125 / 192) true))))
            (Tree.witness (-21 / 32) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-127 / 192) true))
          (Tree.witness (-127 / 192) true))))
    (Tree.split
      (Tree.witness (-127 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-7 / 24) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-55 / 192) true)))
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-127 / 192) true))
                  (Tree.witness (-127 / 192) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-19 / 64) true))
              (Tree.witness (13 / 96) false))
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-21 / 32) true)))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLRTree : Tree :=
  (Tree.witness (-7 / 24) true)

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-64 / 47) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-192 / 143) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-13 / 48) true))
                  (Tree.witness (13 / 96) false))
                (Tree.witness (-192 / 143) false)))
            (Tree.witness (13 / 96) false))
          (Tree.witness (-9 / 32) true))
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.witness (-96 / 71) false)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (-96 / 71) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 143) false)))))
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-192 / 143) false))))))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.witness (-7 / 24) true))
        (Tree.witness (1 / 8) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 192) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-53 / 192) true))))
            (Tree.witness (1 / 8) false)))
        (Tree.witness (1 / 8) false))
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 143) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-9 / 32) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (13 / 96) false)
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.witness (-55 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.split
                      (Tree.witness (-64 / 47) false)
                      (Tree.witness (-127 / 192) true)))
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-21 / 32) true))))))
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.split
                (Tree.witness (25 / 192) false)
                (Tree.witness (-2 / 3) true)))))
        (Tree.witness (25 / 192) false))))

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRLR)

private def cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRRTree : Tree :=
  (Tree.witness (-7 / 24) true)

private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRLRLLRRRRLLRLR)

public theorem cover5LLRRRRRRRLRLLRRLRLLRRRRLLRL_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLRRLRLLRRRRLLRL

end CFM.Six.PhaseCover
