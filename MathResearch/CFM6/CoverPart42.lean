module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 29) true)
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (-64 / 19) true)))
          (Tree.witness (64) false))
        (Tree.split
          (Tree.witness (-43 / 96) true)
          (Tree.split
            (Tree.witness (32) false)
            (Tree.witness (-83 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 192) true)
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (-96 / 23) true)))
          (Tree.split
            (Tree.witness (24) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 5) false)
                (Tree.witness (-71 / 192) true))
              (Tree.split
                (Tree.witness (-192 / 53) true)
                (Tree.split
                  (Tree.witness (-4) true)
                  (Tree.witness (-71 / 192) true))))))
        (Tree.split
          (Tree.witness (-27 / 64) true)
          (Tree.witness (192 / 17) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 9) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 7) true)
                  (Tree.witness (-107 / 192) true))
                (Tree.witness (96 / 7) false))
              (Tree.split
                (Tree.witness (73 / 192) false)
                (Tree.witness (-192 / 47) true)))
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 25) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-48 / 11) true))))
          (Tree.split
            (Tree.witness (96 / 7) false)
            (Tree.split
              (Tree.witness (64 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 25) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-192 / 43) true))))))
      (Tree.split
        (Tree.witness (-192 / 49) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 5) false)
            (Tree.witness (-24 / 5) true))
          (Tree.witness (32 / 3) false)))))

private theorem cover2RLLLLLL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover2RLLLLLLTree (by decide +kernel)

public theorem cover2RLLLLLL_checked : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover2RLLLLLL
private def cover5LLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (43 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.split
                (Tree.witness (-96 / 43) true)
                (Tree.split
                  (Tree.witness (-96 / 43) true)
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (-96 / 43) true)))))
            (Tree.witness (37 / 192) false)))
        (Tree.split
          (Tree.witness (19 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-16 / 7) true)
                      (Tree.witness (35 / 192) false))
                    (Tree.witness (-192 / 167) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (37 / 192) false)
                        (Tree.split
                          (Tree.witness (-32 / 27) false)
                          (Tree.split
                            (Tree.witness (-96 / 41) true)
                            (Tree.split
                              (Tree.witness (35 / 192) false)
                              (Tree.witness (-64 / 55) false)))))
                      (Tree.witness (17 / 96) false))
                    (Tree.witness (-192 / 167) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.witness (-96 / 79) false))
                  (Tree.split
                    (Tree.witness (11 / 64) false)
                    (Tree.witness (-192 / 161) false)))))
            (Tree.witness (17 / 96) false))))
      (Tree.witness (17 / 96) false)))

private theorem cover5LLRRLRLLR : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover5LLRRLRLLRTree (by decide +kernel)

public theorem cover5LLRRLRLLR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := cover5LLRRLRLLR
private def cover5LLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-12 / 11) false)
                    (Tree.witness (-9 / 16) true))
                  (Tree.witness (-55 / 96) true)))
              (Tree.witness (-192 / 167) false))
            (Tree.witness (-19 / 32) true))
          (Tree.witness (-113 / 192) true))
        (Tree.witness (-29 / 48) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 163) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 169) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-67 / 96) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (11 / 64) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRLRRR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) 3 cover5LLRRLRRRTree (by decide +kernel)

public theorem cover5LLRRLRRR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1), (-1), (0)⟩ : Box) := cover5LLRRLRRR
private def cover5LLRRRRLLLLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 192) true)
                    (Tree.split
                      (Tree.witness (-15 / 64) true)
                      (Tree.split
                        (Tree.witness (-11 / 48) true)
                        (Tree.witness (-192 / 85) true))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-16 / 7) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (17 / 96) false))
              (Tree.witness (-192 / 85) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (11 / 64) false))
              (Tree.witness (-96 / 41) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 41) true)
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.witness (-96 / 41) true)))
          (Tree.witness (1 / 6) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-12 / 5) true))

private theorem cover5LLRRRRLLLLRRRRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRLLLLRRRRLLLTree (by decide +kernel)

public theorem cover5LLRRRRLLLLRRRRLLL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := cover5LLRRRRLLLLRRRRLLL
private def cover5LLRRRRLLLLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (-192 / 85) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-64 / 27) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (31 / 192) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 85) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-192 / 83) true)))
          (Tree.split
            (Tree.witness (-192 / 83) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-12 / 5) true))
              (Tree.witness (-96 / 41) true)))))
      (Tree.witness (-12 / 5) true)))

private theorem cover5LLRRRRLLLLRRRRLRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRLLLLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRLLLLRRRRLRRL : Exterior false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRLLLLRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-101 / 192) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-109 / 192) true)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-16 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-115 / 192) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRLLLLRRRRLRRRLL : Exterior false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRLLLLRRRRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-11 / 24) true)
          (Tree.witness (-192 / 79) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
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
                      (Tree.witness (-37 / 64) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-12 / 5) true)
                (Tree.witness (-109 / 192) true))
              (Tree.witness (-109 / 192) true))
            (Tree.witness (-73 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.witness (-47 / 96) true)
          (Tree.witness (-192 / 79) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 16) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-31 / 96) true)))
        (Tree.split
          (Tree.witness (-13 / 24) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-25 / 64) true))))))

private theorem cover5LLRRRRLLLLRRRRLRRRLR : Exterior false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRLLLLRRRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLRRRL : Exterior false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRRRLRRRLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLRRRLR)

private def cover5LLRRRRLLLLRRRRLRRRRTree : Tree :=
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
          (Tree.witness (-192 / 79) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 77) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (-192 / 77) true))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-192 / 79) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-192 / 79) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRLLLLRRRRLRRRR : Exterior false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRLLLLRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLRRR : Exterior false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLRRRRLRRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLRRRR)


private theorem cover5LLRRRRLLLLRRRRLRR : Exterior false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRLLLLRRRRLRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLRRR)


private theorem cover5LLRRRRLLLLRRRRLR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-3 / 4), (-5 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-5 / 8), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLRRRRLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLRR)

public theorem cover5LLRRRRLLLLRRRRLR_checked : Exterior false true false (⟨(-1 / 8), (0), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := cover5LLRRRRLLLLRRRRLR
private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRRLLTree : Tree :=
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
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRRLRTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 37) true)
                    (Tree.witness (-115 / 192) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))))))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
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
                      (Tree.witness (-53 / 192) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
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
                        (Tree.witness (-115 / 192) true)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRRRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (15 / 32), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (15 / 32), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (64 / 13) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-19 / 32) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (5 / 32) false)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRRRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRRRRLRRR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRRRRLRR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (9 / 16), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRRRRLRR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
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
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLLTree : Tree :=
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-29 / 48) true)))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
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
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRLTree : Tree :=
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
                (Tree.witness (-50000000 / 18699419) true))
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
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true))))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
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
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-8 / 3) true)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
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
                      (Tree.witness (-29 / 48) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRRTree : Tree :=
  (Tree.witness (25000000 / 5300587) true)

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (63 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (63 / 256)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLLTree : Tree :=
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-8 / 3) true))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true)))))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (-50000000 / 18699419) true)))))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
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
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRLR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-50000000 / 38852541) false)))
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (127 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          Tree.localLeaf))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRRL : Exterior false true false (⟨(-47 / 256), (-187 / 1024), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-187 / 1024), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    Tree.localLeaf))
                (Tree.witness (-50000000 / 18699419) true))))
          Tree.localLeaf)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true))))
          Tree.localLeaf)))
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
                    Tree.localLeaf)))
              (Tree.witness (25000000 / 5300587) true)))
          Tree.localLeaf)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    Tree.localLeaf)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (25000000 / 5300587) true)))
          Tree.localLeaf))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRRR : Exterior false true false (⟨(-187 / 1024), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-187 / 1024), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-187 / 1024), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-187 / 1024), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLRTree : Tree :=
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
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLR : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-93 / 512), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRL : Exterior false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-93 / 512), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-8 / 3) true)))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (259 / 512), (519 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (259 / 512), (519 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLRLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 18699419) true))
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
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLRL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (581 / 1024), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (581 / 1024), (127 / 512), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLRRTree : Tree :=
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
              (Tree.witness (-8 / 3) true)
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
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
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))))))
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
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLRR : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (581 / 1024), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (581 / 1024), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLR : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (581 / 1024), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (581 / 1024), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (259 / 512), (519 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLRTree : Tree :=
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
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLR : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-399 / 1024), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-185 / 1024), (-399 / 1024), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRL : Exterior false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-399 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-185 / 1024), (-399 / 1024), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLLTree : Tree :=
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
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (259 / 512), (519 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (259 / 512), (519 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLRLTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (581 / 1024), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (581 / 1024), (127 / 512), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 18699419) true)))
                (Tree.witness (15679283 / 100000000) false)))))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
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
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (581 / 1024), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (581 / 1024), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (581 / 1024), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (581 / 1024), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRL : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (259 / 512), (519 / 1024), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (519 / 1024), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRR : Exterior false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-399 / 1024), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 = (⟨(-185 / 1024), (-23 / 128), (-399 / 1024), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-185 / 1024), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 = (⟨(-185 / 1024), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (127 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (127 / 512), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-8 / 3) true)))
                (Tree.witness (15679283 / 100000000) false))
              Tree.localLeaf)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              Tree.localLeaf)))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        Tree.localLeaf)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false))
              Tree.localLeaf)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              Tree.localLeaf))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              Tree.localLeaf)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 4 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (291 / 512), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (291 / 512), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRL : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (259 / 512), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (259 / 512), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRR : Exterior false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-199 / 512), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 = (⟨(-93 / 512), (-23 / 128), (-199 / 512), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-47 / 256), (-93 / 512), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 0 = (⟨(-93 / 512), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (63 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (63 / 256), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (145 / 256), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (145 / 256), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRL : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (129 / 256), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (129 / 256), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 2 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-99 / 256), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 = (⟨(-47 / 256), (-23 / 128), (-99 / 256), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRRR)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRR_checked : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (65 / 128), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLRLLRLLLLRR
private def cover7LLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 192) true)
                    (Tree.witness (-143 / 192) true))
                  (Tree.witness (-19 / 192) true))
                (Tree.witness (-19 / 192) true)))
            (Tree.split
              (Tree.witness (-11 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (-5 / 48) true))
                (Tree.witness (-5 / 48) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 192) true)
              (Tree.witness (-48) true))
            (Tree.split
              (Tree.witness (-7 / 64) true)
              (Tree.split
                (Tree.witness (-192 / 5) true)
                (Tree.split
                  (Tree.witness (-3 / 32) true)
                  (Tree.witness (-64 / 3) true)))))
          (Tree.witness (-11 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (49 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 192) true)
              (Tree.split
                (Tree.witness (-7 / 64) true)
                (Tree.split
                  (Tree.witness (192 / 119) false)
                  (Tree.witness (-7 / 64) true))))
            (Tree.split
              (Tree.witness (-9 / 64) true)
              (Tree.split
                (Tree.witness (-11 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 24) false)
                    (Tree.witness (-1 / 8) true))
                  (Tree.witness (-1 / 8) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 192) true)
                  (Tree.witness (-192 / 5) true))
                (Tree.witness (13 / 64) false)))
            (Tree.witness (5 / 24) false))
          (Tree.witness (-9 / 64) true)))))

private theorem cover7LLLLLL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover7LLLLLLTree (by decide +kernel)

private def cover7LLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (43 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 48) true)
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-5 / 48) true))))
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (-151 / 192) true))))
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 192) true)
                      (Tree.witness (35 / 192) false))
                    (Tree.witness (-29 / 192) true)))
                (Tree.witness (-1 / 8) true)))
            (Tree.witness (3 / 16) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (41 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (19 / 96) false)
                    (Tree.witness (-23 / 192) true))
                  (Tree.witness (-23 / 192) true))
                (Tree.witness (37 / 192) false)))
            (Tree.witness (35 / 192) false)))
        (Tree.witness (3 / 16) false))))

private theorem cover7LLLLLR : Exterior false false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover7LLLLLRTree (by decide +kernel)


private theorem cover7LLLLL : Exterior false false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7LLLLLL) (hr.symm ▸ cover7LLLLLR)

private def cover7LLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 19) true)
              (Tree.witness (-17 / 96) true))
            (Tree.witness (32 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 192) true)
                  (Tree.witness (73 / 192) false))
                (Tree.witness (-5 / 24) true))
              (Tree.witness (-41 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 17) false)
                (Tree.split
                  (Tree.witness (-37 / 192) true)
                  (Tree.split
                    (Tree.witness (-48 / 13) true)
                    (Tree.split
                      (Tree.witness (-13 / 64) true)
                      (Tree.split
                        (Tree.witness (-8 / 5) false)
                        (Tree.witness (-13 / 64) true))))))
              (Tree.split
                (Tree.witness (64 / 33) false)
                (Tree.witness (-41 / 192) true))))))
      (Tree.witness (-19 / 96) true))
    (Tree.witness (-35 / 192) true))

private theorem cover7LLLLRLL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover7LLLLRLLTree (by decide +kernel)

private def cover7LLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 85) false)
              (Tree.split
                (Tree.witness (-5 / 32) true)
                (Tree.witness (192 / 89) false)))
            (Tree.witness (192 / 89) false))
          (Tree.witness (64 / 31) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 96) true)
                (Tree.witness (192 / 91) false))
              (Tree.witness (-7 / 48) true))
            (Tree.split
              (Tree.witness (96 / 47) false)
              (Tree.witness (-17 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.witness (-161 / 192) true))
            (Tree.split
              (Tree.witness (64 / 31) false)
              (Tree.split
                (Tree.witness (-7 / 48) true)
                (Tree.witness (192 / 95) false))))))
      (Tree.witness (24 / 13) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 96) true)
                (Tree.witness (-167 / 192) true))
              (Tree.split
                (Tree.witness (-1 / 6) true)
                (Tree.split
                  (Tree.witness (192 / 91) false)
                  (Tree.witness (-17 / 96) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 192) true)
                (Tree.witness (48 / 23) false))
              (Tree.witness (-35 / 192) true))))
        (Tree.split
          (Tree.witness (-35 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.witness (-17 / 96) true))
            (Tree.witness (-11 / 64) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 103) false)
              (Tree.split
                (Tree.witness (-7 / 32) true)
                (Tree.witness (-192 / 43) true)))
            (Tree.split
              (Tree.witness (64 / 33) false)
              (Tree.witness (-23 / 96) true)))
          (Tree.witness (192 / 103) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 39) false)
              (Tree.witness (-11 / 48) true))
            (Tree.witness (-5 / 24) true))
          (Tree.split
            (Tree.witness (-48 / 29) false)
            (Tree.split
              (Tree.witness (192 / 103) false)
              (Tree.split
                (Tree.witness (-7 / 32) true)
                (Tree.split
                  (Tree.witness (192 / 103) false)
                  (Tree.witness (-5 / 24) true)))))))))

private theorem cover7LLLLRLRL : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover7LLLLRLRLTree (by decide +kernel)

private def cover7LLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 64) true)
          (Tree.witness (192 / 103) false))
        (Tree.split
          (Tree.witness (-35 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (2) false)
              (Tree.witness (-1 / 6) true))
            (Tree.split
              (Tree.witness (192 / 103) false)
              (Tree.witness (-35 / 192) true)))))
      (Tree.witness (192 / 103) false))
    (Tree.split
      (Tree.witness (-35 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-15 / 64) true)
          (Tree.witness (192 / 103) false))
        (Tree.split
          (Tree.witness (-47 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 17) false)
              (Tree.witness (-47 / 192) true))
            (Tree.witness (-23 / 96) true))))))

private theorem cover7LLLLRLRR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover7LLLLRLRRTree (by decide +kernel)


private theorem cover7LLLLRLR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7LLLLRLRL) (hr.symm ▸ cover7LLLLRLRR)


private theorem cover7LLLLRL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7LLLLRLL) (hr.symm ▸ cover7LLLLRLR)

private def cover7LLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 64) true)
          (Tree.split
            (Tree.witness (-11 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 96) false)
                (Tree.witness (-11 / 64) true))
              (Tree.witness (-11 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (65 / 192) false)
                (Tree.witness (-11 / 48) true))
              (Tree.witness (-15 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-37 / 192) true)
                      (Tree.witness (192 / 101) false))
                    (Tree.split
                      (Tree.witness (-17 / 96) true)
                      (Tree.split
                        (Tree.witness (-64 / 41) false)
                        (Tree.split
                          (Tree.witness (21 / 64) false)
                          (Tree.witness (-5 / 24) true)))))
                  (Tree.witness (3 / 8) false))
                (Tree.split
                  (Tree.witness (-5 / 24) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 192) true)
                      (Tree.split
                        (Tree.witness (-64 / 41) false)
                        (Tree.witness (-41 / 192) true)))
                    (Tree.split
                      (Tree.witness (-41 / 192) true)
                      (Tree.split
                        (Tree.witness (-64 / 41) false)
                        (Tree.witness (-41 / 192) true))))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 103) false)
                    (Tree.witness (59 / 192) false)))
                (Tree.witness (-15 / 64) true))))
          (Tree.split
            (Tree.witness (7 / 24) false)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 16) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-35 / 192) true)
                    (Tree.witness (-173 / 192) true))
                  (Tree.witness (65 / 192) false)))
              (Tree.witness (55 / 192) false)))))
      (Tree.witness (-19 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-37 / 192) true)
        (Tree.witness (-43 / 192) true))
      (Tree.witness (-15 / 64) true)))

private theorem cover7LLLLRRL : Exterior false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover7LLLLRRLTree (by decide +kernel)

private def cover7LLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 192) true)
              (Tree.witness (-79 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.witness (-17 / 96) true))
                (Tree.witness (-16 / 11) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-163 / 192) true)
                  (Tree.split
                    (Tree.witness (2) false)
                    (Tree.witness (-161 / 192) true)))
                (Tree.witness (-83 / 96) true))))
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.witness (-192 / 127) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 192) true)
            (Tree.split
              (Tree.witness (64 / 31) false)
              (Tree.split
                (Tree.witness (-37 / 192) true)
                (Tree.witness (2) false))))
          (Tree.witness (-35 / 192) true)))
      (Tree.split
        (Tree.witness (-163 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.witness (2) false))
          (Tree.split
            (Tree.witness (-79 / 96) true)
            (Tree.split
              (Tree.witness (192 / 101) false)
              (Tree.witness (-85 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-163 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-77 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 24) false)
                (Tree.witness (-27 / 32) true))
              (Tree.witness (-55 / 64) true)))
          (Tree.split
            (Tree.witness (-79 / 96) true)
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.witness (-57 / 64) true)))))
      (Tree.witness (-55 / 64) true)))

private theorem cover7LLLLRRRLLL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) 0 cover7LLLLRRRLLLTree (by decide +kernel)

private def cover7LLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 49) false)
              (Tree.witness (-192 / 121) false))
            (Tree.witness (64 / 35) false))
          (Tree.witness (-96 / 61) false))
        (Tree.split
          (Tree.witness (192 / 101) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 16) true)
              (Tree.split
                (Tree.witness (-43 / 192) true)
                (Tree.split
                  (Tree.witness (-48 / 31) false)
                  (Tree.witness (-7 / 32) true))))
            (Tree.split
              (Tree.witness (24 / 13) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 35) false)
                    (Tree.witness (-23 / 96) true))
                  (Tree.witness (-47 / 192) true))
                (Tree.witness (96 / 53) false))))))
      (Tree.split
        (Tree.witness (-64 / 41) false)
        (Tree.witness (24 / 13) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-167 / 192) true)
                  (Tree.split
                    (Tree.witness (1 / 3) false)
                    (Tree.witness (-83 / 96) true)))
                (Tree.witness (-43 / 48) true))
              (Tree.witness (-29 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (65 / 192) false)
                (Tree.witness (-192 / 119) false))
              (Tree.witness (71 / 192) false)))
          (Tree.split
            (Tree.witness (-173 / 192) true)
            (Tree.witness (-32 / 19) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 53) false)
              (Tree.split
                (Tree.witness (53 / 192) false)
                (Tree.witness (-169 / 192) true)))
            (Tree.split
              (Tree.witness (64 / 35) false)
              (Tree.witness (61 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 192) true)
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (-37 / 192) true)))
              (Tree.witness (-57 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 16) false)
                    (Tree.witness (-11 / 48) true))
                  (Tree.witness (-11 / 48) true))
                (Tree.split
                  (Tree.witness (-96 / 59) false)
                  (Tree.witness (192 / 109) false)))
              (Tree.split
                (Tree.witness (17 / 64) false)
                (Tree.witness (-11 / 12) true))))))
      (Tree.split
        (Tree.witness (-11 / 12) true)
        (Tree.split
          (Tree.witness (192 / 103) false)
          (Tree.witness (-29 / 32) true)))))

private theorem cover7LLLLRRRLLR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 cover7LLLLRRRLLRTree (by decide +kernel)


private theorem cover7LLLLRRRLL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLLLRRRLLL) (hr.symm ▸ cover7LLLLRRRLLR)

private def cover7LLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 96) true)
            (Tree.witness (-17 / 96) true))
          (Tree.witness (-11 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-169 / 192) true)
            (Tree.witness (-37 / 192) true))
          (Tree.witness (-3 / 16) true))
        (Tree.witness (-169 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-12 / 7) false)
          (Tree.witness (-15 / 64) true))
        (Tree.split
          (Tree.witness (-91 / 96) true)
          (Tree.split
            (Tree.witness (-96 / 59) false)
            (Tree.witness (-43 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-181 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 192) true)
              (Tree.split
                (Tree.witness (-43 / 192) true)
                (Tree.witness (-91 / 96) true)))
            (Tree.witness (-49 / 192) true)))
        (Tree.witness (-185 / 192) true))))

private theorem cover7LLLLRRRLR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover7LLLLRRRLRTree (by decide +kernel)


private theorem cover7LLLLRRRL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLLLRRRLL) (hr.symm ▸ cover7LLLLRRRLR)

private def cover7LLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 64) true)
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.witness (-77 / 96) true)))
              (Tree.witness (96 / 49) false))
            (Tree.split
              (Tree.witness (-1 / 6) true)
              (Tree.split
                (Tree.witness (-35 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (64 / 35) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 6) true)
                (Tree.split
                  (Tree.witness (-35 / 192) true)
                  (Tree.witness (192 / 29) true)))
              (Tree.witness (192 / 103) false))
            (Tree.witness (-3 / 16) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 192) true)
              (Tree.split
                (Tree.witness (-37 / 192) true)
                (Tree.witness (5 / 24) false)))
            (Tree.witness (-35 / 192) true))
          (Tree.witness (-17 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 96) true)
              (Tree.witness (64 / 35) false))
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 96) true)
                  (Tree.witness (-85 / 96) true))
                (Tree.witness (-85 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.split
                (Tree.witness (16 / 9) false)
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (12 / 7) false))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-13 / 64) true)
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 101) false)
            (Tree.witness (-15 / 64) true))
          (Tree.witness (-1 / 4) true))
        (Tree.witness (96 / 53) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 35) false)
            (Tree.split
              (Tree.witness (-13 / 64) true)
              (Tree.split
                (Tree.witness (-41 / 192) true)
                (Tree.witness (17 / 64) false))))
          (Tree.split
            (Tree.witness (192 / 115) false)
            (Tree.witness (-25 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 17) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 35) false)
                (Tree.witness (-169 / 192) true))
              (Tree.witness (192 / 107) false)))
          (Tree.witness (96 / 59) false)))))

private theorem cover7LLLLRRRRL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover7LLLLRRRRLTree (by decide +kernel)

private def cover7LLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-49 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 192) true)
              (Tree.witness (96 / 55) false))
            (Tree.witness (-49 / 192) true))
          (Tree.witness (-1 / 4) true)))
      (Tree.split
        (Tree.witness (-1 / 4) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-41 / 192) true)
                (Tree.witness (-181 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 4) true)
                  (Tree.witness (-181 / 192) true))
                (Tree.witness (-181 / 192) true)))
            (Tree.witness (-1 / 4) true))
          (Tree.witness (-47 / 192) true)))))

private theorem cover7LLLLRRRRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) 4 cover7LLLLRRRRRTree (by decide +kernel)


private theorem cover7LLLLRRRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLLLRRRRL) (hr.symm ▸ cover7LLLLRRRRR)


private theorem cover7LLLLRRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7LLLLRRRL) (hr.symm ▸ cover7LLLLRRRR)


private theorem cover7LLLLRR : Exterior false false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7LLLLRRL) (hr.symm ▸ cover7LLLLRRR)


private theorem cover7LLLLR : Exterior false false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover7LLLLRL) (hr.symm ▸ cover7LLLLRR)


private theorem cover7LLLL : Exterior false false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLLLL) (hr.symm ▸ cover7LLLLR)

private def cover7LLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 11) true)
            (Tree.split
              (Tree.witness (-9 / 64) true)
              (Tree.witness (-192 / 11) true)))
          (Tree.witness (-11 / 64) true))
        (Tree.witness (192 / 65) false))
      (Tree.split
        (Tree.witness (-9 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-48) true)))
          (Tree.witness (-31 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 192) true)
                  (Tree.witness (-12) true))
                (Tree.split
                  (Tree.witness (-17 / 96) true)
                  (Tree.witness (-96 / 5) true)))
              (Tree.witness (-48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 6) true)
                  (Tree.witness (-192 / 11) true))
                (Tree.witness (-1 / 6) true))
              (Tree.witness (48) true))))
        (Tree.witness (-192 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-16) true)
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.witness (-64 / 3) true)))
              (Tree.witness (-192 / 5) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 7) true)
                (Tree.witness (7 / 32) false))
              (Tree.split
                (Tree.witness (-96 / 5) true)
                (Tree.split
                  (Tree.witness (7 / 32) false)
                  (Tree.witness (-24) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 32) true)
                  (Tree.witness (-192 / 5) true))
                (Tree.split
                  (Tree.witness (-35 / 192) true)
                  (Tree.split
                    (Tree.witness (-192 / 5) true)
                    (Tree.witness (-43 / 192) true)))))
            (Tree.split
              (Tree.witness (-5 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 96) true)
                  (Tree.witness (-192) true))
                (Tree.witness (-17 / 96) true)))))
        (Tree.split
          (Tree.witness (-24) true)
          (Tree.split
            (Tree.witness (32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96) true)
                (Tree.split
                  (Tree.witness (-23 / 96) true)
                  (Tree.witness (48) true)))
              (Tree.witness (96) true)))))))

private theorem cover7LLLRLL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover7LLLRLLTree (by decide +kernel)

private def cover7LLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 96) false)
            (Tree.split
              (Tree.witness (-192 / 7) true)
              (Tree.witness (41 / 192) false)))
          (Tree.witness (13 / 64) false))
        (Tree.split
          (Tree.witness (-19 / 96) true)
          (Tree.witness (11 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-96) true)
              (Tree.witness (11 / 48) false))
            (Tree.witness (-48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 21) false)
              (Tree.witness (-7 / 32) true))
            (Tree.witness (48 / 17) false))
          (Tree.split
            (Tree.split
              (Tree.witness (3) false)
              (Tree.split
                (Tree.witness (-7 / 32) true)
                (Tree.witness (32 / 11) false)))
            (Tree.witness (192 / 71) false)))))
    (Tree.split
      (Tree.witness (3 / 16) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-32) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (13 / 64) false))
        (Tree.split
          (Tree.witness (-23 / 96) true)
          (Tree.witness (11 / 64) false)))))

private theorem cover7LLLRLRL : Exterior false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover7LLLRLRLTree (by decide +kernel)

private def cover7LLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-24) true)
        (Tree.split
          (Tree.witness (43 / 192) false)
          (Tree.split
            (Tree.witness (-192 / 7) true)
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.witness (-64 / 3) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 192) true)
              (Tree.split
                (Tree.witness (-16) true)
                (Tree.witness (-13 / 64) true)))
            (Tree.witness (-31 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24) true)
                (Tree.split
                  (Tree.witness (-31 / 192) true)
                  (Tree.split
                    (Tree.witness (-3 / 16) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-53 / 64) true)
                        (Tree.witness (-48) true))
                      (Tree.witness (-11 / 64) true)))))
              (Tree.witness (-32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-96) true)
                (Tree.witness (-3 / 16) true))
              (Tree.witness (-192) true))))
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-32) true)
                (Tree.split
                  (Tree.witness (192) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-192) true))
                      (Tree.witness (15679283 / 100000000) false))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.split
      (Tree.witness (-24) true)
      (Tree.split
        (Tree.witness (-96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 67) false)
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (48) true)))
          (Tree.witness (96) true)))))

private theorem cover7LLLRLRRL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover7LLLRLRRLTree (by decide +kernel)

private def cover7LLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (19 / 96) false)
          (Tree.split
            (Tree.witness (-64) true)
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-96) true))))
        (Tree.witness (37 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (24) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64) true)
        (Tree.split
          (Tree.witness (23 / 96) false)
          (Tree.witness (96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32) true)
            (Tree.witness (-47 / 192) true))
          (Tree.witness (24) true))
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.split
            (Tree.witness (96 / 5) true)
            (Tree.witness (31 / 192) false))))))

private theorem cover7LLLRLRRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 cover7LLLRLRRRTree (by decide +kernel)


private theorem cover7LLLRLRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover7LLLRLRRL) (hr.symm ▸ cover7LLLRLRRR)


private theorem cover7LLLRLR : Exterior false false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7LLLRLRL) (hr.symm ▸ cover7LLLRLRR)


private theorem cover7LLLRL : Exterior false false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7LLLRLL) (hr.symm ▸ cover7LLLRLR)

private def cover7LLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-43 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 192) true)
                  (Tree.witness (-64 / 3) true))
                (Tree.witness (-19 / 96) true)))
            (Tree.split
              (Tree.witness (-43 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 192) true)
                  (Tree.split
                    (Tree.witness (-32) true)
                    (Tree.witness (-11 / 48) true)))
                (Tree.witness (-41 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 4) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (64 / 33) false)
                    (Tree.witness (-64 / 9) true))
                  (Tree.witness (48 / 25) false))
                (Tree.witness (-11 / 48) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 48) true)
                    (Tree.witness (-192 / 107) false))
                  (Tree.witness (-1 / 4) true))
                (Tree.witness (-1 / 4) true)))))
        (Tree.split
          (Tree.witness (16 / 7) false)
          (Tree.split
            (Tree.witness (64 / 29) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.witness (-48) true))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.split
        (Tree.witness (-7 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.split
                (Tree.witness (192 / 83) false)
                (Tree.witness (-47 / 192) true)))
            (Tree.witness (-5 / 24) true))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover7LLLRRL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover7LLLRRLTree (by decide +kernel)

private def cover7LLLRRRLTree : Tree :=
  (Tree.witness (-47 / 192) true)

private theorem cover7LLLRRRL : Exterior false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover7LLLRRRLTree (by decide +kernel)

private def cover7LLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 96) true)
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 24) true)
                      (Tree.witness (-96) true))
                    (Tree.witness (-7 / 32) true))))
              (Tree.witness (-47 / 192) true)))
          (Tree.witness (-7 / 32) true)))
      (Tree.split
        (Tree.witness (-7 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 192) true)
                (Tree.witness (-89 / 96) true))
              (Tree.witness (-185 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-43 / 48) true)
                      (Tree.split
                        (Tree.witness (-96) true)
                        (Tree.witness (-7 / 8) true)))
                    (Tree.witness (-13 / 64) true)))
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (-55 / 64) true)))
              (Tree.witness (-43 / 192) true)))
          (Tree.witness (-13 / 64) true))))
    (Tree.split
      (Tree.witness (-23 / 96) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-49 / 192) true)))))

private theorem cover7LLLRRRRLL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover7LLLRRRRLLTree (by decide +kernel)

private def cover7LLLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 83) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96) true)
            (Tree.witness (-15 / 64) true))
          (Tree.witness (48) true))
        (Tree.split
          (Tree.witness (-41 / 192) true)
          (Tree.witness (24) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 25) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (48 / 19) false))
        (Tree.witness (-47 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 13) false)
                (Tree.witness (96) true))
              (Tree.split
                (Tree.witness (12 / 5) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192) true)
                      (Tree.witness (-29 / 32) true))
                    (Tree.witness (192 / 7) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96) true)
                      (Tree.split
                        (Tree.witness (192 / 7) true)
                        (Tree.witness (-89 / 96) true)))
                    (Tree.witness (32) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 192) true)
                    (Tree.split
                      (Tree.witness (192 / 5) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-185 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1 / 4) true)
                          (Tree.witness (-61 / 64) true))
                        (Tree.witness (-61 / 64) true))
                      (Tree.witness (-185 / 192) true)))
                  (Tree.split
                    (Tree.witness (-91 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1 / 4) true)
                        (Tree.witness (-89 / 96) true))
                      (Tree.witness (-1638027 / 6250000) true)))))))
          (Tree.witness (192 / 83) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 4) true)
                (Tree.witness (192 / 5) true))
              (Tree.split
                (Tree.witness (-43 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (32) true))
                  (Tree.witness (5 / 48) false))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (64 / 29) false)))))

private theorem cover7LLLRRRRLRL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover7LLLRRRRLRLTree (by decide +kernel)

private def cover7LLLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (192 / 83) false)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover7LLLRRRRLRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover7LLLRRRRLRRTree (by decide +kernel)


private theorem cover7LLLRRRRLR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLLRRRRLRL) (hr.symm ▸ cover7LLLRRRRLRR)


private theorem cover7LLLRRRRL : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLLRRRRLL) (hr.symm ▸ cover7LLLRRRRLR)

private def cover7LLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-11 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 192) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 4) true)
              (Tree.split
                (Tree.witness (12) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover7LLLRRRRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover7LLLRRRRRTree (by decide +kernel)


private theorem cover7LLLRRRR : Exterior false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover7LLLRRRRL) (hr.symm ▸ cover7LLLRRRRR)


private theorem cover7LLLRRR : Exterior false false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover7LLLRRRL) (hr.symm ▸ cover7LLLRRRR)


private theorem cover7LLLRR : Exterior false false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover7LLLRRL) (hr.symm ▸ cover7LLLRRR)


private theorem cover7LLLR : Exterior false false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLLRL) (hr.symm ▸ cover7LLLRR)


private theorem cover7LLL : Exterior false false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(-1), (0), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover7LLLL) (hr.symm ▸ cover7LLLR)

public theorem cover7LLL_checked : Exterior false false false (⟨(-1), (0), (-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover7LLL

end CFM.Six.PhaseCover
