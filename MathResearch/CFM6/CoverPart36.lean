module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2LRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 11) false)
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.split
                (Tree.witness (-32 / 21) false)
                (Tree.witness (192 / 137) false))))
          (Tree.witness (-48 / 31) false))
        (Tree.witness (-64 / 43) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 23) false)
              (Tree.witness (-73 / 96) true))
            (Tree.witness (32 / 23) false))
          (Tree.split
            (Tree.witness (-8 / 5) false)
            (Tree.witness (192 / 145) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 64) true)
            (Tree.split
              (Tree.witness (32 / 23) false)
              (Tree.witness (-151 / 192) true)))
          (Tree.witness (-96 / 61) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.split
            (Tree.witness (-32 / 21) false)
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.split
                (Tree.witness (-192 / 121) false)
                (Tree.witness (-145 / 192) true)))))
        (Tree.witness (-149 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-79 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.witness (16 / 5) true))
              (Tree.witness (-51 / 64) true)))
          (Tree.split
            (Tree.witness (-41 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 25) false)
                  (Tree.witness (-13 / 16) true))
                (Tree.split
                  (Tree.witness (16 / 5) true)
                  (Tree.witness (-27 / 32) true)))
              (Tree.witness (-79 / 96) true))))
        (Tree.witness (-5 / 6) true))))

private theorem cover2LRLLLRLRLL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover2LRLLLRLRLLTree (by decide +kernel)

private def cover2LRLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 35) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.witness (-2 / 3) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (-8 / 5) false)
            (Tree.witness (192 / 145) false))))
      (Tree.witness (64 / 49) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.witness (-192 / 115) false))
                (Tree.witness (64 / 49) false))
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 71) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-115 / 192) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-32 / 19) false)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 23) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 143) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 143) false)
                  (Tree.witness (-37 / 48) true))
                (Tree.witness (64 / 23) true)))
            (Tree.witness (192 / 143) false)))
        (Tree.split
          (Tree.witness (-143 / 192) true)
          (Tree.split
            (Tree.witness (-145 / 192) true)
            (Tree.split
              (Tree.witness (192 / 145) false)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover2LRLLLRLRLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover2LRLLLRLRLRTree (by decide +kernel)


private theorem cover2LRLLLRLRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLRLRLL) (hr.symm ▸ cover2LRLLLRLRLR)

private def cover2LRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 115) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-8 / 5) false)
            (Tree.split
              (Tree.witness (48 / 37) false)
              (Tree.witness (-12 / 7) false)))
          (Tree.witness (-96 / 53) false))
        (Tree.witness (-48 / 29) false)))
    (Tree.split
      (Tree.witness (-192 / 113) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 39) false)
                (Tree.split
                  (Tree.witness (192 / 163) false)
                  (Tree.witness (-169 / 192) true)))
              (Tree.split
                (Tree.witness (-192 / 113) false)
                (Tree.witness (-43 / 48) true))))
          (Tree.witness (-96 / 53) false))
        (Tree.witness (-32 / 19) false))))

private theorem cover2LRLLLRLRRL : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover2LRLLLRLRRLTree (by decide +kernel)

private def cover2LRLLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 43) true)
            (Tree.split
              (Tree.witness (-192 / 115) false)
              (Tree.witness (48 / 37) false)))
          (Tree.witness (4 / 3) false))
        (Tree.split
          (Tree.witness (-64 / 35) false)
          (Tree.witness (64 / 53) false)))
      (Tree.witness (-96 / 17) true))
    (Tree.split
      (Tree.witness (192 / 163) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-12 / 7) false)
          (Tree.witness (96 / 73) false))
        (Tree.split
          (Tree.witness (-96 / 55) false)
          (Tree.witness (96 / 83) false)))))

private theorem cover2LRLLLRLRRRL : Exterior true false true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover2LRLLLRLRRRLTree (by decide +kernel)

private def cover2LRLLLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-12 / 7) false)
            (Tree.split
              (Tree.witness (32 / 25) false)
              (Tree.witness (-48 / 29) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 39) false)
                  (Tree.witness (-53 / 96) true))
                (Tree.witness (-96 / 55) false))
              (Tree.witness (-48 / 29) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-12 / 7) false)
                  (Tree.witness (96 / 73) false))
                (Tree.split
                  (Tree.witness (-32 / 19) false)
                  (Tree.witness (64 / 51) false)))
              (Tree.witness (-12 / 7) false))))
        (Tree.split
          (Tree.witness (64 / 51) false)
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.witness (192 / 157) false))))
      (Tree.split
        (Tree.witness (-96 / 53) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.witness (32 / 27) false))
          (Tree.split
            (Tree.witness (-97 / 192) true)
            (Tree.split
              (Tree.witness (-23 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 107) false)
                  (Tree.witness (-107 / 192) true))
                (Tree.witness (-48 / 25) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 39) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 9) false)
            (Tree.split
              (Tree.witness (192 / 155) false)
              (Tree.witness (-12 / 7) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-16 / 9) false))
              (Tree.witness (-12 / 7) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-64 / 35) false))
              (Tree.witness (-137 / 192) true)))))
      (Tree.witness (-96 / 53) false)))

private theorem cover2LRLLLRLRRRRL : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover2LRLLLRLRRRRLTree (by decide +kernel)

private def cover2LRLLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 157) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 53) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 48) true)
                  (Tree.witness (24 / 19) false))
                (Tree.witness (-96 / 55) false)))
            (Tree.split
              (Tree.witness (96 / 35) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-57 / 64) true)
                  (Tree.witness (8 / 3) true))
                (Tree.split
                  (Tree.witness (-175 / 192) true)
                  (Tree.witness (192 / 155) false))))))
        (Tree.witness (192 / 151) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 35) false)
            (Tree.witness (12 / 11) false))
          (Tree.split
            (Tree.witness (-32 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 27) false)
                (Tree.split
                  (Tree.witness (-192 / 103) false)
                  (Tree.witness (47 / 48) false)))
              (Tree.witness (-64 / 35) false))))
        (Tree.witness (8 / 7) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 109) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 149) false)
              (Tree.witness (-16 / 9) false))
            (Tree.witness (96 / 77) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-192 / 109) false)
                  (Tree.witness (96 / 77) false)))
              (Tree.witness (-151 / 192) true))
            (Tree.split
              (Tree.witness (192 / 157) false)
              (Tree.witness (-79 / 96) true)))))
      (Tree.witness (-64 / 33) false)))

private theorem cover2LRLLLRLRRRRR : Exterior true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 2 cover2LRLLLRLRRRRRTree (by decide +kernel)


private theorem cover2LRLLLRLRRRR : Exterior true false true (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (0), (1 / 4), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 4), (0), (1 / 4), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover2LRLLLRLRRRRL) (hr.symm ▸ cover2LRLLLRLRRRRR)


private theorem cover2LRLLLRLRRR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2LRLLLRLRRRL) (hr.symm ▸ cover2LRLLLRLRRRR)


private theorem cover2LRLLLRLRR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2LRLLLRLRRL) (hr.symm ▸ cover2LRLLLRLRRR)


private theorem cover2LRLLLRLR : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2LRLLLRLRL) (hr.symm ▸ cover2LRLLLRLRR)

public theorem cover2LRLLLRLR_checked : Exterior true false true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := cover2LRLLLRLR
private def cover5LLRRRRRLLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-67 / 192) true)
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
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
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
                                    (Tree.split
                                      (Tree.witness (-29 / 96) true)
                                      (Tree.split
                                        (Tree.witness (-60607241 / 100000000) true)
                                        (Tree.witness (-1638027 / 6250000) true))))
                                  (Tree.witness (25000000 / 5300587) true)))
                              (Tree.witness (25000000 / 5300587) true))))))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRLLLRLRRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 cover5LLRRRRRLLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-9 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 96) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLLLRLRRRRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 cover5LLRRRRRLLLRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRRRLRLTree : Tree :=
  (Tree.witness (-73 / 192) true)

private theorem cover5LLRRRRRLLLRLRRRRLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 cover5LLRRRRRLLLRLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRRRLRRLLLTree : Tree :=
  (Tree.witness (-59 / 192) true)

private theorem cover5LLRRRRRLLLRLRRRRLRRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRLLLRLRRRRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRRRLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-59 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLLLRLRRRRLRRLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRLLLRLRRRRLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-31 / 96) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-21 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.witness (-115 / 192) true))))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-23 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 64) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (25000000 / 5300587) true)))
                      (Tree.witness (-115 / 192) true))
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (-21 / 64) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-61 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-23 / 64) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-61 / 192) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLLLRLRRRRLRRLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRLLLRLRRRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRRRLRRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRRRLRRLLRR)


private theorem cover5LLRRRRRLLLRLRRRRLRRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRRRLRRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRRRLRRLLR)

private def cover5LLRRRRRLLLRLRRRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.witness (-67 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (13 / 96) false))))
            (Tree.witness (23 / 192) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-31 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-25 / 64) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-83 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-71 / 192) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-65 / 192) true)))))

private theorem cover5LLRRRRRLLLRLRRRRLRRLR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 1 cover5LLRRRRRLLLRLRRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRRRLRRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRRRLRRLR)

private def cover5LLRRRRRLLLRLRRRRLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRLLLRLRRRRLRRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRLLLRLRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRRRLRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRRRLRRR)


private theorem cover5LLRRRRRLLLRLRRRRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRRRLRR)


private theorem cover5LLRRRRRLLLRLRRRRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRRRLR)

private def cover5LLRRRRRLLLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-107 / 192) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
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
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-23 / 48) true))
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-17 / 48) true)
                          (Tree.witness (11 / 96) false))
                        (Tree.split
                          (Tree.witness (-115 / 192) true)
                          (Tree.witness (1 / 8) false)))
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-60607241 / 100000000) true)))))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLLLRLRRRRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 2 cover5LLRRRRRLLLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRRRR)


private theorem cover5LLRRRRRLLLRLRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRRR)

public theorem cover5LLRRRRRLLLRLRRR_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRLLLRLRRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 96) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-8 / 3) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-8 / 3) true))
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLRR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-93 / 512), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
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
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 18699419) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 18699419) true))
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
                      (Tree.witness (15679283 / 100000000) false)))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (519 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (519 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRRRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 18699419) true))))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 18699419) true)))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 18699419) true))))))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (519 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-401 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-401 / 1024), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-201 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-201 / 512), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRR_checked : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-101 / 256), (-25 / 64), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRLLRRRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (-50000000 / 18699419) true))
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.split
                              (Tree.witness (-50000000 / 38852541) false)
                              (Tree.split
                                (Tree.witness (-1638027 / 6250000) true)
                                (Tree.split
                                  (Tree.witness (-1638027 / 6250000) true)
                                  (Tree.witness (-50000000 / 38852541) false)))))
                          (Tree.witness (-50000000 / 38852541) false))
                        (Tree.witness (-50000000 / 38852541) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true))))))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false))))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true))))
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 149) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))))))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRLTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-192 / 149) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 41) true)
                          (Tree.witness (-192 / 149) false))
                        (Tree.witness (-50000000 / 38852541) false))))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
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
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-192 / 149) false))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-192 / 149) false))))))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-97 / 256), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-97 / 256), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLL
private def cover5LLRRRRRRRLRLLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-61 / 192) true)
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (-21 / 64) true)
      (Tree.witness (192 / 43) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (3 / 8), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLLLTree : Tree :=
  (Tree.split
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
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
              (Tree.witness (-192 / 149) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-48 / 37) false))
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-48 / 37) false)))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (32 / 7) true))
                          (Tree.witness (15679283 / 100000000) false))))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-48 / 37) false)))
          (Tree.witness (29 / 192) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-48 / 37) false))))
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
                        (Tree.witness (-48 / 37) false))
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (-48 / 37) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (29 / 192) false)))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-48 / 37) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLLLTree : Tree :=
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
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 37) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-48 / 37) false))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))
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
                        (Tree.witness (32 / 7) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (29 / 192) false)))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (33 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (33 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-64 / 49) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-48 / 37) false))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLLRTree : Tree :=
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
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 37) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (32 / 7) true)
                          (Tree.witness (-48 / 37) false))
                        (Tree.witness (192 / 41) true)))
                    (Tree.witness (32 / 7) true))
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-64 / 49) false))
                        (Tree.witness (192 / 41) true))))))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (192 / 41) true))))
                  (Tree.witness (29 / 192) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 41) true))))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (29 / 192) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))))))
    (Tree.witness (32 / 7) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLRTree : Tree :=
  (Tree.witness (32 / 7) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-48 / 37) false))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (32 / 7) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (32 / 7) true))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (33 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (33 / 64), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRRTree : Tree :=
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
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (29 / 192) false)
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
          (Tree.witness (7 / 48) false)
          (Tree.witness (-17 / 64) true))
        (Tree.witness (29 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.split
                              (Tree.split
                                (Tree.witness (32 / 7) true)
                                (Tree.witness (29 / 192) false))
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true))))
                        (Tree.witness (192 / 41) true))
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (32 / 7) true))))
                  (Tree.witness (29 / 192) false)))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (32 / 7) true)))))
            (Tree.witness (7 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (32 / 7) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (7 / 48) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (32 / 7) true))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (21 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (21 / 32), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (5 / 8), (11 / 16), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLL
private def cover7LLRLRRRRLRRRRLLRLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32 / 23) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 137) false)
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-137 / 192) true))))
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (19 / 192) false))))
          (Tree.witness (-32 / 23) false))
        (Tree.witness (-137 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.witness (-1 / 3) true))
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.witness (-1 / 3) true)))
          (Tree.witness (-24 / 17) false)))
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-133 / 192) true)
                      (Tree.split
                        (Tree.witness (-137 / 192) true)
                        (Tree.witness (-31 / 96) true)))
                    (Tree.witness (-137 / 192) true)))
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-23 / 32) true)))
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-137 / 192) true)
                        (Tree.witness (-31 / 96) true))
                      (Tree.witness (-59 / 192) true))
                    (Tree.witness (-17 / 24) true)))
                (Tree.split
                  (Tree.witness (-5 / 16) true)
                  (Tree.witness (-23 / 32) true)))
              (Tree.witness (-21 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-17 / 24) true))))
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.witness (-5 / 16) true)))))))

private theorem cover7LLRLRRRRLRRRRLLRLLLLLLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLLLLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-32 / 23) false)
      (Tree.split
        (Tree.witness (-96 / 67) false)
        (Tree.split
          (Tree.witness (7 / 64) false)
          (Tree.witness (-35 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-21 / 64) true)
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.witness (-24 / 17) false)))
      (Tree.split
        (Tree.witness (-31 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 96) true)
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.witness (-64 / 45) false)))
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-137 / 192) true)))
              (Tree.witness (-21 / 64) true))
            (Tree.witness (-19 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.witness (-31 / 96) true)))))))

private theorem cover7LLRLRRRRLRRRRLLRLLLLLLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLLLLLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLLLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLLLR)

private def cover7LLRLRRRRLRRRRLLRLLLLLLRTree : Tree :=
  (Tree.witness (-24 / 17) false)

private theorem cover7LLRLRRRRLRRRRLLRLLLLLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (13 / 16), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (13 / 16), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRRLLRLLLLLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (13 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (13 / 16), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLLR)

private def cover7LLRLRRRRLRRRRLLRLLLLLRLLLTree : Tree :=
  (Tree.witness (-45 / 64) true)

private theorem cover7LLRLRRRRLRRRRLLRLLLLLRLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 cover7LLRLRRRRLRRRRLLRLLLLLRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-24 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.split
                      (Tree.witness (-64 / 45) false)
                      (Tree.witness (-17 / 24) true)))
                  (Tree.witness (-96 / 67) false))
                (Tree.witness (-17 / 24) true))
              (Tree.witness (-137 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (32 / 21) false))
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (96 / 25) true))
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.witness (32 / 21) false)))))))
        (Tree.split
          (Tree.witness (-192 / 133) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 133) false)
                      (Tree.split
                        (Tree.witness (-61 / 192) true)
                        (Tree.witness (-137 / 192) true)))
                    (Tree.witness (-31 / 96) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.witness (192 / 127) false))
                  (Tree.witness (-192 / 133) false)))))))
      (Tree.witness (-64 / 45) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-137 / 192) true)
          (Tree.witness (192 / 49) true))
        (Tree.split
          (Tree.witness (-45 / 64) true)
          (Tree.split
            (Tree.witness (96 / 25) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-137 / 192) true)))))
      (Tree.split
        (Tree.witness (-133 / 192) true)
        (Tree.witness (-192 / 133) false))))

private theorem cover7LLRLRRRRLRRRRLLRLLLLLRLLRL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRLLRLLLLLRLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (-1 / 3) true))
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (-1 / 3) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-133 / 192) true)
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.witness (-5 / 16) true)))
                (Tree.witness (-137 / 192) true)))
            (Tree.witness (-133 / 192) true)))
        (Tree.split
          (Tree.witness (-137 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.witness (-61 / 192) true)))
                (Tree.witness (-17 / 24) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.witness (-137 / 192) true))
              (Tree.witness (-139 / 192) true)))))
      (Tree.witness (-67 / 96) true))
    (Tree.witness (-23 / 32) true))

private theorem cover7LLRLRRRRLRRRRLLRLLLLLRLLRR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRLLRLLLLLRLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLLLRLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRLLRR)


private theorem cover7LLRLRRRRLRRRRLLRLLLLLRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRLLR)

private def cover7LLRLRRRRLRRRRLLRLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-64 / 45) false)
    (Tree.witness (-71 / 96) true))

private theorem cover7LLRLRRRRLRRRRLLRLLLLLRLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) 0 cover7LLRLRRRRLRRRRLLRLLLLLRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 67) false)
          (Tree.split
            (Tree.witness (-192 / 133) false)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.split
                        (Tree.witness (-61 / 192) true)
                        (Tree.witness (-137 / 192) true)))
                    (Tree.witness (-31 / 96) true))
                  (Tree.witness (-59 / 192) true))
                (Tree.witness (-192 / 133) false)))))
        (Tree.split
          (Tree.witness (-96 / 67) false)
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.witness (-5 / 16) true)
                (Tree.witness (-96 / 67) false))))))
      (Tree.witness (-64 / 45) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 45) false)
            (Tree.witness (-35 / 48) true))
          (Tree.split
            (Tree.witness (3 / 2) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.witness (192 / 127) false))
                  (Tree.witness (-16 / 11) false)))
              (Tree.witness (96 / 25) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 45) false)
            (Tree.witness (-35 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 133) false)
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 133) false)
                      (Tree.witness (-139 / 192) true))
                    (Tree.witness (192 / 127) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 133) false)
                      (Tree.witness (-23 / 32) true))
                    (Tree.witness (-59 / 192) true)))
                (Tree.witness (-192 / 133) false))
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (-139 / 192) true))))))
      (Tree.witness (-96 / 67) false)))

private theorem cover7LLRLRRRRLRRRRLLRLLLLLRLRRL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRLLRLLLLLRLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.witness (-31 / 96) true)))
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.split
                    (Tree.witness (-35 / 48) true)
                    (Tree.witness (-5 / 16) true)))))
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-23 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (-139 / 192) true))
              (Tree.witness (-35 / 48) true))
            (Tree.witness (-47 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-35 / 48) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.witness (-61 / 192) true)))))
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-137 / 192) true)
                  (Tree.witness (19 / 192) false))
                (Tree.witness (-35 / 48) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.split
            (Tree.witness (-192 / 133) false)
            (Tree.witness (-139 / 192) true)))
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.split
            (Tree.witness (-96 / 67) false)
            (Tree.witness (-139 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-137 / 192) true)
        (Tree.split
          (Tree.witness (-143 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 64) true)
                    (Tree.split
                      (Tree.witness (64 / 43) false)
                      (Tree.witness (-35 / 48) true)))
                  (Tree.split
                    (Tree.witness (-47 / 64) true)
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.witness (-139 / 192) true))))
                (Tree.witness (-35 / 48) true))
              (Tree.witness (-47 / 64) true))
            (Tree.witness (-71 / 96) true))))
      (Tree.witness (-71 / 96) true)))

private theorem cover7LLRLRRRRLRRRRLLRLLLLLRLRRR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRLLRLLLLLRLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLLLRLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRLRRR)


private theorem cover7LLRLRRRRLRRRRLLRLLLLLRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRLRR)


private theorem cover7LLRLRRRRLRRRRLLRLLLLLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRLR)

private def cover7LLRLRRRRLRRRRLLRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-71 / 96) true)
      (Tree.split
        (Tree.witness (-192 / 137) false)
        (Tree.witness (-35 / 48) true)))
    (Tree.witness (-96 / 67) false))

private theorem cover7LLRLRRRRLRRRRLLRLLLLLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRRLLRLLLLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLRR)


private theorem cover7LLRLRRRRLRRRRLLRLLLLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLLR)

private def cover7LLRLRRRRLRRRRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-137 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 24) true)
                    (Tree.witness (-11 / 32) true))
                  (Tree.split
                    (Tree.witness (-45 / 64) true)
                    (Tree.witness (-11 / 32) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.split
                      (Tree.witness (-21 / 64) true)
                      (Tree.witness (-45 / 64) true)))
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.witness (-61 / 192) true)))
                (Tree.witness (-17 / 24) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 32) false)
                (Tree.witness (-17 / 24) true))
              (Tree.witness (-139 / 192) true))))
        (Tree.split
          (Tree.witness (17 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-137 / 192) true)
                    (Tree.witness (-61 / 192) true))
                  (Tree.witness (17 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-71 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1 / 3) true)
                        (Tree.witness (-35 / 48) true))
                      (Tree.witness (-35 / 48) true)))
                  (Tree.witness (19 / 192) false))))
            (Tree.witness (1 / 12) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-143 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.split
                    (Tree.witness (-35 / 48) true)
                    (Tree.witness (-1 / 3) true)))
                (Tree.witness (-23 / 32) true))
              (Tree.witness (-35 / 48) true))
            (Tree.witness (-35 / 48) true)))
        (Tree.split
          (Tree.witness (-143 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.witness (-1 / 3) true))
                  (Tree.split
                    (Tree.witness (-139 / 192) true)
                    (Tree.witness (-1 / 3) true)))
                (Tree.witness (-137 / 192) true))
              (Tree.witness (-35 / 48) true))
            (Tree.witness (-35 / 48) true)))))
    (Tree.witness (-17 / 24) true))

private theorem cover7LLRLRRRRLRRRRLLRLLLLR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 1 cover7LLRLRRRRLRRRRLLRLLLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLLR)

private def cover7LLRLRRRRLRRRRLLRLLLRLLTree : Tree :=
  (Tree.witness (-21 / 64) true)

private theorem cover7LLRLRRRRLRRRRLLRLLLRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLRLLLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (-96 / 67) false))))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 96) true)
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (-96 / 67) false))))
              (Tree.witness (-67 / 192) true))))
        (Tree.witness (3 / 2) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.witness (-45 / 64) true)))
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-137 / 192) true)))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.split
                      (Tree.witness (-67 / 96) true)
                      (Tree.split
                        (Tree.witness (-139 / 192) true)
                        (Tree.witness (-65 / 192) true)))))
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (-17 / 24) true)))
              (Tree.witness (-67 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 25) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 17) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 17) true)
                    (Tree.witness (-23 / 32) true))
                  (Tree.witness (-139 / 192) true)))
              (Tree.witness (96 / 25) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.witness (48 / 13) true))
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.split
                (Tree.witness (32 / 21) false)
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-23 / 32) true))))))))
    (Tree.witness (-11 / 32) true))

private theorem cover7LLRLRRRRLRRRRLLRLLLRLRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLLRLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-31 / 96) true)
    (Tree.split
      (Tree.witness (3 / 2) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 133) false)
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (-96 / 67) false))
              (Tree.witness (3 / 2) false)))
          (Tree.witness (32 / 21) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 67) false)
            (Tree.split
              (Tree.witness (-16 / 11) false)
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (-96 / 67) false))))
          (Tree.witness (192 / 127) false)))))

private theorem cover7LLRLRRRRLRRRRLLRLLLRLRLRLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 cover7LLRLRRRRLRRRRLLRLLLRLRLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-21 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (-16 / 11) false)))
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.witness (-139 / 192) true))))
        (Tree.witness (-11 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.witness (-23 / 32) true))))
        (Tree.witness (-11 / 32) true))))

private theorem cover7LLRLRRRRLRRRRLLRLLLRLRLRLRL : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLRLLLRLRLRLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 43) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-21 / 64) true)))
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-139 / 192) true)))
        (Tree.witness (192 / 127) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-23 / 32) true))
                  (Tree.witness (-21 / 64) true))
                (Tree.witness (-5 / 16) true)))
            (Tree.witness (64 / 43) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (-31 / 96) true))
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (-31 / 96) true))))
            (Tree.witness (-137 / 192) true)))
        (Tree.witness (64 / 43) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.witness (-5 / 16) true))
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-61 / 192) true)))
              (Tree.witness (-23 / 32) true))
            (Tree.witness (-35 / 48) true))
          (Tree.witness (-35 / 48) true))
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.witness (-17 / 24) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-31 / 96) true))
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-31 / 96) true)))
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-139 / 192) true))
          (Tree.witness (-35 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 3) true)
            (Tree.witness (3 / 2) false))
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.witness (-139 / 192) true)))))))

private theorem cover7LLRLRRRRLRRRRLLRLLLRLRLRLRR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLRLLLRLRLRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLRLRLRLR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRLRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRLRLRR)


private theorem cover7LLRLRRRRLRRRRLLRLLLRLRLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRLRLR)

private def cover7LLRLRRRRLRRRRLLRLLLRLRLRRTree : Tree :=
  (Tree.witness (-65 / 192) true)

private theorem cover7LLRLRRRRLRRRRLLRLLLRLRLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (11 / 16), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (11 / 16), (3 / 4)⟩ : Box) 0 cover7LLRLRRRRLRRRRLLRLLLRLRLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLRLRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRLRR)


private theorem cover7LLRLRRRRLRRRRLLRLLLRLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRLR)

private def cover7LLRLRRRRLRRRRLLRLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 133) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 67) false)
              (Tree.witness (32 / 21) false))
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.witness (3 / 2) false)))
          (Tree.witness (-64 / 45) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 67) false)
                (Tree.witness (-23 / 32) true))
              (Tree.witness (-65 / 192) true)))
          (Tree.witness (-16 / 11) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-45 / 64) true)
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 43) false)
                    (Tree.witness (-137 / 192) true))
                  (Tree.witness (-139 / 192) true))
                (Tree.witness (-139 / 192) true))))
          (Tree.witness (-35 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.witness (192 / 127) false))
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.witness (96 / 65) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-11 / 16) true)
              (Tree.witness (-3 / 8) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (-137 / 192) true))
                (Tree.witness (-23 / 32) true))
              (Tree.witness (-35 / 96) true)))))))

private theorem cover7LLRLRRRRLRRRRLLRLLLRLRRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLLRLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 133) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-16 / 11) false)
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.witness (-192 / 133) false)
              (Tree.witness (-65 / 192) true)))
          (Tree.witness (-96 / 67) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 96) true)
                    (Tree.witness (-17 / 24) true))
                  (Tree.witness (-23 / 32) true))
                (Tree.witness (-139 / 192) true)))
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 131) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-137 / 192) true)
                      (Tree.witness (-96 / 65) false))
                    (Tree.witness (-35 / 48) true)))
                (Tree.witness (-137 / 192) true))))
          (Tree.witness (-139 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.witness (-96 / 65) false)))
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (64 / 43) false)))
              (Tree.witness (-35 / 96) true))
            (Tree.witness (-31 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 131) false)
                (Tree.witness (-137 / 192) true))
              (Tree.witness (-23 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 11) false)
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.witness (-47 / 64) true)))
              (Tree.witness (-17 / 48) true)))))))

private theorem cover7LLRLRRRRLRRRRLLRLLLRLRRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLLRLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLRLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRRR)


private theorem cover7LLRLRRRRLRRRRLLRLLLRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLRR)


private theorem cover7LLRLRRRRLRRRRLLRLLLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRLR)

private def cover7LLRLRRRRLRRRRLLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-21 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 48) true)
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-23 / 64) true)))))
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.witness (-17 / 24) true)))
        (Tree.witness (-37 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-17 / 48) true))
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-17 / 48) true)))))
          (Tree.split
            (Tree.witness (-11 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (-17 / 48) true))
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (-67 / 192) true)))
              (Tree.witness (-35 / 48) true))))
        (Tree.witness (-71 / 192) true))))

private theorem cover7LLRLRRRRLRRRRLLRLLLRRL : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 cover7LLRLRRRRLRRRRLLRLLLRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (-17 / 24) true))
                (Tree.witness (-17 / 24) true))
              (Tree.witness (-17 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 192) true)
                  (Tree.split
                    (Tree.witness (-21 / 64) true)
                    (Tree.witness (-139 / 192) true)))
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (-35 / 48) true)))
              (Tree.witness (-67 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.witness (-11 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (64 / 17) true))
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (-17 / 24) true))))
          (Tree.witness (-23 / 32) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (-11 / 32) true))
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (-65 / 192) true)))
          (Tree.witness (-139 / 192) true))
        (Tree.witness (-47 / 64) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-71 / 192) true)
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.witness (-65 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (-35 / 48) true)))
              (Tree.witness (-71 / 192) true)))))
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 32) true)
                (Tree.witness (-139 / 192) true))
              (Tree.witness (-3 / 8) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.witness (-139 / 192) true))
              (Tree.witness (-35 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (-3 / 8) true))
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (-35 / 96) true)))))))

private theorem cover7LLRLRRRRLRRRRLLRLLLRRRLL : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLLRRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRRLLRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 192) true)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (-35 / 48) true)))
              (Tree.witness (-11 / 32) true))
            (Tree.witness (-5 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.witness (-65 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (-47 / 64) true))
              (Tree.witness (-65 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (64 / 17) true))
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-47 / 64) true))))
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (96 / 65) false))
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (-47 / 64) true)))))
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.witness (-47 / 64) true))
                (Tree.witness (-71 / 96) true))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (-65 / 192) true))
            (Tree.witness (3 / 32) false))
          (Tree.witness (-17 / 24) true))
        (Tree.witness (-47 / 64) true)))
    (Tree.split
      (Tree.witness (-21 / 64) true)
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 192) true)
                (Tree.witness (-23 / 32) true))
              (Tree.witness (-23 / 64) true))
            (Tree.witness (-31 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 48) true)
              (Tree.witness (-23 / 64) true))
            (Tree.split
              (Tree.witness (-139 / 192) true)
              (Tree.witness (-17 / 48) true)))))))

private theorem cover7LLRLRRRRLRRRRLLRLLLRRRLR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 4 cover7LLRLRRRRLRRRRLLRLLLRRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLRRRL : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-15 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-15 / 16), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRRRLR)

private def cover7LLRLRRRRLRRRRLLRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-45 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.witness (-3 / 8) true))
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.witness (-71 / 192) true)))
            (Tree.witness (-45 / 64) true)))
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.witness (-139 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.split
                  (Tree.witness (-1 / 3) true)
                  (Tree.witness (-139 / 192) true)))
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.witness (-31 / 96) true)))
            (Tree.witness (-35 / 48) true))
          (Tree.witness (-71 / 96) true))
        (Tree.witness (-71 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-47 / 64) true))
                (Tree.witness (-23 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 192) true)
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (-17 / 48) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.witness (-17 / 48) true))
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.witness (-67 / 192) true)))))
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.witness (-17 / 24) true)))))

private theorem cover7LLRLRRRRLRRRRLLRLLLRRRR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 3 cover7LLRLRRRRLRRRRLLRLLLRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRRLLRLLLRRR : Exterior false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (13 / 16), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (13 / 16), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRRRR)


private theorem cover7LLRLRRRRLRRRRLLRLLLRR : Exterior false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-1 / 4), (-3 / 16), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(-1 / 16), (0), (-3 / 16), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRRR)


private theorem cover7LLRLRRRRLRRRRLLRLLLR : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLRR)


private theorem cover7LLRLRRRRLRRRRLLRLLL : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRRLLRLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRRLLRLLLR)

public theorem cover7LLRLRRRRLRRRRLLRLLL_checked : Exterior false false false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (3 / 4), (7 / 8), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := cover7LLRLRRRRLRRRRLLRLLL

end CFM.Six.PhaseCover
