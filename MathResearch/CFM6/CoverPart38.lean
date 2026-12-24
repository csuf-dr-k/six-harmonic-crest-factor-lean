module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2LRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 27) false)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 27) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 155) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 55) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 24) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 31) true)
                          (Tree.witness (192 / 167) false))
                        (Tree.split
                          (Tree.witness (-37 / 64) true)
                          (Tree.split
                            (Tree.witness (-37 / 64) true)
                            (Tree.split
                              (Tree.witness (-60607241 / 100000000) true)
                              (Tree.witness (-64 / 33) false)))))
                      (Tree.witness (-60607241 / 100000000) true))))
                (Tree.witness (192 / 173) false)))
            (Tree.witness (16 / 15) false))))
      (Tree.split
        (Tree.witness (191 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 151) false)
              (Tree.split
                (Tree.witness (96 / 79) false)
                (Tree.split
                  (Tree.witness (64 / 51) false)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (96 / 79) false)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (8 / 7) false)))))

private theorem cover2LRLLR : Exterior true false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 cover2LRLLRTree (by decide +kernel)

public theorem cover2LRLLR_checked : Exterior true false true (⟨(-1), (0), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := cover2LRLLR
private def cover5LLRRLRLLLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 17) true)
              (Tree.witness (-2) true))
            (Tree.witness (32 / 3) true))
          (Tree.split
            (Tree.witness (47 / 192) false)
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.split
                (Tree.witness (12) true)
                (Tree.witness (7 / 32) false)))))
        (Tree.witness (48 / 5) true))
      (Tree.split
        (Tree.witness (43 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15 / 64) false)
              (Tree.witness (-192 / 91) true))
            (Tree.split
              (Tree.witness (192 / 19) true)
              (Tree.split
                (Tree.witness (192 / 19) true)
                (Tree.witness (43 / 192) false))))
          (Tree.witness (7 / 32) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-24 / 23) false)
        (Tree.split
          (Tree.witness (-64 / 31) true)
          (Tree.split
            (Tree.witness (-192 / 95) true)
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.witness (-192 / 95) true)))))
      (Tree.split
        (Tree.witness (-64 / 61) false)
        (Tree.split
          (Tree.witness (-96 / 89) false)
          (Tree.split
            (Tree.witness (-64 / 31) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.split
                    (Tree.witness (-192 / 91) true)
                    (Tree.witness (7 / 32) false)))
                (Tree.witness (5 / 24) false))
              (Tree.witness (-192 / 181) false)))))))

private theorem cover5LLRRLRLLLRLRLLLLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover5LLRRLRLLLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (12) true)
      (Tree.split
        (Tree.witness (1 / 4) false)
        (Tree.witness (96 / 11) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 91) false)
          (Tree.witness (-103 / 192) true))
        (Tree.split
          (Tree.witness (64 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 3) true)
              (Tree.split
                (Tree.witness (192 / 19) true)
                (Tree.witness (-16 / 15) false)))
            (Tree.witness (192 / 19) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 91) false)
          (Tree.split
            (Tree.witness (-16 / 15) false)
            (Tree.witness (-109 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.witness (-12 / 11) false))
              (Tree.witness (-64 / 61) false))
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.witness (-192 / 181) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.witness (41 / 192) false))
              (Tree.witness (-16 / 15) false))
            (Tree.split
              (Tree.witness (96 / 11) true)
              (Tree.witness (-96 / 89) false)))))))

private theorem cover5LLRRLRLLLRLRLLLLR : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 2 cover5LLRRLRLLLRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRLLLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRLRLLLLL) (hr.symm ▸ cover5LLRRLRLLLRLRLLLLR)

private def cover5LLRRLRLLLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (41 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 32) false)
                (Tree.split
                  (Tree.witness (192 / 19) true)
                  (Tree.witness (41 / 192) false)))
              (Tree.witness (192 / 19) true))
            (Tree.witness (19 / 96) false)))
        (Tree.witness (19 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-101 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 95) true)
                    (Tree.split
                      (Tree.witness (-96 / 47) true)
                      (Tree.split
                        (Tree.witness (-192 / 95) true)
                        (Tree.witness (64 / 7) true))))
                  (Tree.witness (-64 / 31) true))
                (Tree.witness (-2) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 5) true)
                  (Tree.split
                    (Tree.witness (41 / 192) false)
                    (Tree.witness (192 / 23) true)))
                (Tree.split
                  (Tree.witness (-49 / 96) true)
                  (Tree.witness (-64 / 31) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.witness (-33 / 64) true))
              (Tree.split
                (Tree.witness (41 / 192) false)
                (Tree.witness (-13 / 24) true)))))
        (Tree.split
          (Tree.witness (13 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.witness (-192 / 91) true)))
            (Tree.witness (37 / 192) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (11 / 48) false)
          (Tree.witness (192 / 19) true))
        (Tree.witness (13 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 5) true)
                (Tree.witness (-17 / 32) true))
              (Tree.witness (64 / 7) true))
            (Tree.witness (-17 / 32) true)))
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.split
                  (Tree.witness (-13 / 24) true)
                  (Tree.witness (19 / 96) false)))
              (Tree.split
                (Tree.witness (7 / 32) false)
                (Tree.witness (-109 / 192) true)))
            (Tree.witness (19 / 96) false))))))

private theorem cover5LLRRLRLLLRLRLLLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 1 cover5LLRRLRLLLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRLRLLLL) (hr.symm ▸ cover5LLRRLRLLLRLRLLLR)

private def cover5LLRRLRLLLRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 5) true)
        (Tree.split
          (Tree.split
            (Tree.witness (8) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.witness (64 / 7) true)
                  (Tree.split
                    (Tree.witness (5 / 24) false)
                    (Tree.witness (8) true))))
              (Tree.witness (96 / 11) true)))
          (Tree.witness (192 / 23) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 31) true)
              (Tree.witness (96 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 11) true)
                (Tree.witness (-96 / 47) true))
              (Tree.witness (8) true)))
          (Tree.witness (8) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 89) true)
            (Tree.split
              (Tree.witness (-32 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 89) true)
                      (Tree.witness (5 / 24) false))
                    (Tree.witness (192 / 25) true)))
                (Tree.witness (-192 / 91) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 89) true)
              (Tree.witness (96 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.witness (-32 / 15) true))
              (Tree.witness (192 / 29) true))))))
    (Tree.split
      (Tree.witness (64 / 7) true)
      (Tree.split
        (Tree.witness (64 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.witness (-192 / 89) true))
              (Tree.witness (96 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 23) true)
                (Tree.split
                  (Tree.witness (192 / 23) true)
                  (Tree.split
                    (Tree.witness (-32 / 29) false)
                    (Tree.witness (96 / 13) true))))
              (Tree.witness (192 / 23) true)))
          (Tree.witness (8) true)))))

private theorem cover5LLRRLRLLLRLRLLRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRLLLRLRLLRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 23) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (41 / 192) false)
            (Tree.split
              (Tree.witness (8) true)
              (Tree.witness (13 / 64) false)))
          (Tree.witness (8) true))
        (Tree.witness (37 / 192) false))
      (Tree.witness (64 / 9) true)))

private theorem cover5LLRRLRLLLRLRLLRRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 cover5LLRRLRLLLRLRLLRRLLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 23) true)
                (Tree.split
                  (Tree.witness (-64 / 31) true)
                  (Tree.witness (192 / 23) true)))
              (Tree.witness (192 / 23) true)))
          (Tree.witness (-48 / 23) true))
        (Tree.split
          (Tree.witness (64 / 7) true)
          (Tree.split
            (Tree.witness (96 / 11) true)
            (Tree.split
              (Tree.witness (-32 / 15) true)
              (Tree.witness (8) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 11) true)
                (Tree.witness (5 / 24) false))
              (Tree.witness (192 / 23) true))
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.split
                (Tree.witness (8) true)
                (Tree.witness (41 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 31) true)
              (Tree.split
                (Tree.witness (-32 / 15) true)
                (Tree.split
                  (Tree.witness (-64 / 31) true)
                  (Tree.split
                    (Tree.witness (192 / 23) true)
                    (Tree.witness (-48 / 23) true)))))
            (Tree.witness (-192 / 91) true)))
        (Tree.split
          (Tree.witness (8) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.witness (-25 / 48) true))
              (Tree.witness (8) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 23) true)
                  (Tree.split
                    (Tree.witness (192 / 23) true)
                    (Tree.witness (-13 / 24) true)))
                (Tree.witness (13 / 64) false))
              (Tree.split
                (Tree.witness (96 / 13) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 25) true)
                    (Tree.witness (-192 / 91) true))
                  (Tree.witness (192 / 25) true))))))))
    (Tree.split
      (Tree.witness (64 / 9) true)
      (Tree.split
        (Tree.split
          (Tree.witness (8) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 89) true)
                (Tree.split
                  (Tree.witness (-192 / 91) true)
                  (Tree.split
                    (Tree.witness (192 / 25) true)
                    (Tree.witness (-192 / 91) true))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (96 / 13) true))))

private theorem cover5LLRRLRLLLRLRLLRRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRLLLRLRLLRRLRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 32) false)
            (Tree.split
              (Tree.witness (-32 / 15) true)
              (Tree.split
                (Tree.witness (-192 / 91) true)
                (Tree.witness (192 / 25) true))))
          (Tree.witness (41 / 192) false))
        (Tree.witness (-48 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 25) true)
          (Tree.witness (41 / 192) false))
        (Tree.witness (-192 / 89) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 64) false)
        (Tree.witness (-192 / 91) true))
      (Tree.split
        (Tree.witness (13 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 15) true)
                (Tree.split
                  (Tree.witness (192 / 25) true)
                  (Tree.witness (-32 / 15) true)))
              (Tree.witness (19 / 96) false)))
          (Tree.witness (37 / 192) false)))))

private theorem cover5LLRRLRLLLRLRLLRRLRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) 0 cover5LLRRLRLLLRLRLLRRLRRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 25) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 29) true)
              (Tree.split
                (Tree.witness (-13 / 64) true)
                (Tree.witness (64 / 9) true)))
            (Tree.witness (-15 / 64) true)))
        (Tree.witness (-24 / 11) true))
      (Tree.split
        (Tree.witness (192 / 25) true)
        (Tree.split
          (Tree.witness (96 / 13) true)
          (Tree.split
            (Tree.witness (-96 / 43) true)
            (Tree.witness (48 / 7) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (-24 / 11) true))
                (Tree.witness (96 / 13) true)))
            (Tree.witness (-1 / 4) true))
          (Tree.split
            (Tree.witness (19 / 96) false)
            (Tree.witness (-15 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 89) true)
            (Tree.witness (-1 / 4) true))
          (Tree.witness (-96 / 43) true)))
      (Tree.split
        (Tree.witness (48 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 13) true)
                  (Tree.witness (-192 / 89) true))
                (Tree.witness (64 / 9) true)))
            (Tree.witness (64 / 9) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 11) true)
                (Tree.split
                  (Tree.witness (64 / 9) true)
                  (Tree.witness (-24 / 11) true)))
              (Tree.witness (37 / 192) false))
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 32) true)
                  (Tree.witness (-64 / 29) true))
                (Tree.witness (192 / 29) true))))))))

private theorem cover5LLRRLRLLLRLRLLRRLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) 0 cover5LLRRLRLLLRLRLLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRLLRRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (-1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 8), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRLRLLRRLRRL) (hr.symm ▸ cover5LLRRLRLLLRLRLLRRLRRR)


private theorem cover5LLRRLRLLLRLRLLRRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 8), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (1 / 8), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRLRLLRRLRL) (hr.symm ▸ cover5LLRRLRLLLRLRLLRRLRR)


private theorem cover5LLRRLRLLLRLRLLRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 8), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (1 / 8), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRLRLLRRLL) (hr.symm ▸ cover5LLRRLRLLLRLRLLRRLR)

private def cover5LLRRLRLLLRLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 23) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 5) true)
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.witness (192 / 23) true))))
            (Tree.witness (64 / 7) true)))
        (Tree.witness (192 / 23) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 25) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 25) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (41 / 192) false)
                        (Tree.witness (-25 / 48) true))
                      (Tree.witness (192 / 23) true)))
                  (Tree.witness (8) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (41 / 192) false)
                      (Tree.split
                        (Tree.witness (13 / 64) false)
                        (Tree.witness (-64 / 59) false)))
                    (Tree.witness (19 / 96) false))
                  (Tree.split
                    (Tree.witness (64 / 9) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (13 / 64) false)
                        (Tree.witness (-24 / 11) true))
                      (Tree.witness (192 / 25) true))))))
            (Tree.witness (96 / 13) true))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.split
                    (Tree.witness (192 / 25) true)
                    (Tree.split
                      (Tree.witness (19 / 96) false)
                      (Tree.witness (8) true))))
                (Tree.witness (37 / 192) false)))
            (Tree.split
              (Tree.witness (192 / 23) true)
              (Tree.split
                (Tree.witness (8) true)
                (Tree.witness (13 / 64) false)))))
        (Tree.split
          (Tree.witness (96 / 13) true)
          (Tree.split
            (Tree.split
              (Tree.witness (8) true)
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 9) true)
                    (Tree.witness (19 / 96) false))
                  (Tree.witness (64 / 9) true))))
            (Tree.witness (192 / 25) true))))))

private theorem cover5LLRRLRLLLRLRLLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRLLLRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRLLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRLRLLRRL) (hr.symm ▸ cover5LLRRLRLLLRLRLLRRR)


private theorem cover5LLRRLRLLLRLRLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRLRLLRL) (hr.symm ▸ cover5LLRRLRLLLRLRLLRR)


private theorem cover5LLRRLRLLLRLRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRLRLLL) (hr.symm ▸ cover5LLRRLRLLLRLRLLR)

private def cover5LLRRLRLLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 24) false)
            (Tree.split
              (Tree.witness (-32 / 29) false)
              (Tree.witness (13 / 64) false)))
          (Tree.witness (37 / 192) false)))
      (Tree.split
        (Tree.witness (5 / 24) false)
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 43) false)
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.witness (-96 / 89) false)))
              (Tree.witness (5 / 24) false)))
          (Tree.witness (37 / 192) false))))
    (Tree.witness (37 / 192) false))

private theorem cover5LLRRLRLLLRLRLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRLLLRLRLRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 29) true)
                (Tree.witness (-31 / 192) true)))
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.witness (5 / 24) false))))
          (Tree.witness (13 / 64) false))
        (Tree.witness (-3 / 16) true))
      (Tree.witness (-29 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 29) true)
          (Tree.split
            (Tree.witness (-24 / 11) true)
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.witness (-192 / 89) true))))
        (Tree.split
          (Tree.witness (-192 / 85) true)
          (Tree.split
            (Tree.witness (-192 / 85) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 9) true)
                (Tree.witness (-17 / 96) true))
              (Tree.witness (-96 / 43) true)))))
      (Tree.split
        (Tree.witness (13 / 64) false)
        (Tree.split
          (Tree.witness (-11 / 64) true)
          (Tree.split
            (Tree.witness (-19 / 96) true)
            (Tree.split
              (Tree.witness (-37 / 192) true)
              (Tree.witness (-16 / 7) true)))))))

private theorem cover5LLRRLRLLLRLRLRRLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRLLLRLRLRRLLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 13) true)
        (Tree.witness (7 / 32) false))
      (Tree.witness (8) true))
    (Tree.split
      (Tree.witness (37 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 16) true)
          (Tree.witness (96 / 13) true))
        (Tree.witness (13 / 64) false))))

private theorem cover5LLRRLRLLLRLRLRRLRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 cover5LLRRLRLLLRLRLRRLRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 13) true)
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 48) false)
                  (Tree.witness (192 / 25) true))
                (Tree.witness (5 / 24) false))))
          (Tree.witness (-48 / 43) false))
        (Tree.split
          (Tree.witness (96 / 13) true)
          (Tree.witness (-96 / 85) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (192 / 25) true))
            (Tree.witness (37 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 29) false)
              (Tree.witness (-192 / 85) true))
            (Tree.witness (5 / 24) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 23) true)
            (Tree.witness (19 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 43) false)
              (Tree.witness (192 / 25) true))
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (41 / 192) false)
                  (Tree.witness (64 / 9) true))
                (Tree.witness (19 / 96) false)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 13) true)
          (Tree.witness (-192 / 85) true))
        (Tree.witness (96 / 13) true))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 9) true)
          (Tree.split
            (Tree.witness (48 / 7) true)
            (Tree.split
              (Tree.witness (-192 / 83) true)
              (Tree.witness (192 / 31) true))))
        (Tree.witness (48 / 7) true))))

private theorem cover5LLRRLRLLLRLRLRRLRRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRLLLRLRLRRLRRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 24) false)
        (Tree.split
          (Tree.witness (19 / 96) false)
          (Tree.witness (-96 / 83) false)))
      (Tree.witness (3 / 16) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 6) true)
          (Tree.witness (-192 / 83) true))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 13) true)
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-3 / 16) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 41) true)
                (Tree.split
                  (Tree.witness (-192 / 83) true)
                  (Tree.witness (192 / 29) true)))
              (Tree.witness (192 / 29) true))
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.split
                (Tree.witness (-12 / 5) true)
                (Tree.split
                  (Tree.witness (-3 / 16) true)
                  (Tree.split
                    (Tree.witness (-17 / 96) true)
                    (Tree.witness (-64 / 27) true))))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.witness (-13 / 64) true))
            (Tree.witness (-3 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.split
                (Tree.witness (-192 / 83) true)
                (Tree.split
                  (Tree.witness (-19 / 96) true)
                  (Tree.split
                    (Tree.witness (-37 / 192) true)
                    (Tree.witness (-16 / 7) true)))))
            (Tree.witness (37 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 9) true)
            (Tree.witness (3 / 16) false))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.witness (32 / 5) true))
            (Tree.witness (19 / 96) false))))))

private theorem cover5LLRRLRLLLRLRLRRLRRR : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 4), (0)⟩ : Box) 4 cover5LLRRLRLLLRLRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRLRRLRR : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (1 / 4), (3 / 8), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (3 / 8), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRLRLRRLRRL) (hr.symm ▸ cover5LLRRLRLLLRLRLRRLRRR)


private theorem cover5LLRRLRLLLRLRLRRLR : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 8), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (1 / 8), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRLLLRLRLRRLRL) (hr.symm ▸ cover5LLRRLRLLLRLRLRRLRR)


private theorem cover5LLRRLRLLLRLRLRRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-5 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRLRLRRLL) (hr.symm ▸ cover5LLRRLRLLLRLRLRRLR)

private def cover5LLRRLRLLLRLRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 24) true)
            (Tree.split
              (Tree.witness (-37 / 192) true)
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.witness (-37 / 192) true))))
          (Tree.witness (37 / 192) false)))
      (Tree.witness (35 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.witness (-64 / 29) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 24) false)
                  (Tree.witness (-7 / 32) true))
                (Tree.witness (13 / 64) false))
              (Tree.witness (-16 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.witness (-192 / 85) true))
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 24) true)
                      (Tree.split
                        (Tree.witness (192 / 29) true)
                        (Tree.witness (-192 / 85) true)))
                    (Tree.witness (37 / 192) false)))
                (Tree.witness (35 / 192) false))))))
      (Tree.witness (37 / 192) false)))

private theorem cover5LLRRLRLLLRLRLRRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRLLLRLRLRRRLTree (by decide +kernel)

private def cover5LLRRLRLLLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.witness (48 / 7) true))
      (Tree.witness (35 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 64) false)
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.split
                    (Tree.witness (96 / 13) true)
                    (Tree.witness (37 / 192) false)))
                (Tree.witness (35 / 192) false))))
          (Tree.witness (17 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 25) true)
                (Tree.witness (41 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 85) true)
                      (Tree.witness (64 / 9) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (19 / 96) false)
                        (Tree.witness (-96 / 43) true))
                      (Tree.witness (48 / 7) true)))
                  (Tree.witness (48 / 7) true))
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 83) true)
                      (Tree.witness (192 / 29) true))
                    (Tree.split
                      (Tree.witness (13 / 64) false)
                      (Tree.witness (32 / 5) true))))))
            (Tree.split
              (Tree.witness (192 / 25) true)
              (Tree.split
                (Tree.witness (96 / 13) true)
                (Tree.split
                  (Tree.witness (13 / 64) false)
                  (Tree.witness (48 / 7) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.split
                    (Tree.witness (192 / 29) true)
                    (Tree.witness (37 / 192) false)))
                (Tree.witness (35 / 192) false)))
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.witness (35 / 192) false))))))
      (Tree.witness (37 / 192) false)))

private theorem cover5LLRRLRLLLRLRLRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRLLLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRLRLLLRLRLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-5 / 8), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-5 / 8), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRLLLRLRLRRRL) (hr.symm ▸ cover5LLRRLRLLLRLRLRRRR)


private theorem cover5LLRRLRLLLRLRLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRLLLRLRLRRL) (hr.symm ▸ cover5LLRRLRLLLRLRLRRR)


private theorem cover5LLRRLRLLLRLRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRLLLRLRLRL) (hr.symm ▸ cover5LLRRLRLLLRLRLRR)


private theorem cover5LLRRLRLLLRLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (1 / 4), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRLLLRLRLL) (hr.symm ▸ cover5LLRRLRLLLRLRLR)

public theorem cover5LLRRLRLLLRLRL_checked : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := cover5LLRRLRLLLRLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (131 / 256), (33 / 64), (37 / 64), (149 / 256), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (5 / 32) false))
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (-60607241 / 100000000) true)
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
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-60607241 / 100000000) true))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (15679283 / 100000000) false))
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
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-60607241 / 100000000) true)))))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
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
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRR_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (192 / 41) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-39 / 64) true))
                        (Tree.witness (-39 / 64) true)))))
                (Tree.witness (192 / 41) true))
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
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (5 / 32) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 41) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-39 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))))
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
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false)))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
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
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (192 / 41) true))
              (Tree.witness (-39 / 64) true))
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
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-39 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-39 / 64) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (-39 / 64) true)
            (Tree.witness (192 / 41) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-39 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (269 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (269 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (269 / 1024), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (269 / 1024), (135 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (269 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (269 / 1024), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))))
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
              (Tree.witness (-192 / 149) false)))
          (Tree.witness (5 / 32) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLLL : Exterior false true false (⟨(-91 / 512), (-363 / 2048), (-195 / 512), (-779 / 2048), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-363 / 2048), (-195 / 512), (-779 / 2048), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.witness (5 / 32) false))
              (Tree.witness (-39 / 64) true))
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-39 / 64) true))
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-39 / 64) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLLR : Exterior false true false (⟨(-91 / 512), (-363 / 2048), (-779 / 2048), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-363 / 2048), (-779 / 2048), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLL : Exterior false true false (⟨(-91 / 512), (-363 / 2048), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-363 / 2048), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) 1 = (⟨(-91 / 512), (-363 / 2048), (-195 / 512), (-779 / 2048), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-363 / 2048), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) 1 = (⟨(-91 / 512), (-363 / 2048), (-779 / 2048), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-363 / 2048), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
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
            (Tree.witness (-39 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLR : Exterior false true false (⟨(-363 / 2048), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-363 / 2048), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) 0 = (⟨(-91 / 512), (-363 / 2048), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) 0 = (⟨(-363 / 2048), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRRTree : Tree :=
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
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (269 / 1024), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (269 / 1024), (135 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (269 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (269 / 1024), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (529 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (529 / 1024), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-39 / 64) true))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-39 / 64) true)))
          (Tree.witness (5 / 32) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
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
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (15679283 / 100000000) false))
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
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-39 / 64) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.witness (5 / 32) false)
        (Tree.witness (192 / 41) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (5 / 32) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-389 / 1024), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRRTree : Tree :=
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
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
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
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-39 / 64) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-39 / 64) true)))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (192 / 41) true)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRLRTree : Tree :=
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
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-39 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))))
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
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.witness (-60607241 / 100000000) true))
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
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true)))
              (Tree.witness (-1638027 / 6250000) true)))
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
              (Tree.witness (-39 / 64) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (299 / 512), (599 / 1024), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (599 / 1024), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-192 / 149) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (531 / 1024), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (531 / 1024), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (531 / 1024), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (531 / 1024), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true)))))
              (Tree.split
                (Tree.witness (-39 / 64) true)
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
                (Tree.witness (-39 / 64) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-192 / 149) false))
              (Tree.witness (192 / 41) true))
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (192 / 41) true)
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
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRRRTree : Tree :=
  (Tree.split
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
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-39 / 64) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-39 / 64) true))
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-17 / 64) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (299 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (299 / 512), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (265 / 512), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRR_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (33 / 64), (133 / 256), (149 / 256), (75 / 128), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLLRLLLRRRR

end CFM.Six.PhaseCover
