module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 83) false)
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.witness (6 / 5) false)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 32) true)
            (Tree.split
              (Tree.witness (-17 / 32) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-115 / 192) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-64 / 31) false)))
                      (Tree.split
                        (Tree.witness (64 / 55) false)
                        (Tree.split
                          (Tree.witness (-79 / 96) true)
                          (Tree.split
                            (Tree.witness (-96 / 49) false)
                            (Tree.witness (-60607241 / 100000000) true)))))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (96 / 85) false)
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (-60607241 / 100000000) true)))
                        (Tree.witness (-27 / 32) true))))
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-107 / 192) true)
                    (Tree.split
                      (Tree.witness (-113 / 192) true)
                      (Tree.split
                        (Tree.witness (192 / 163) false)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-9 / 16) true)
                              (Tree.split
                                (Tree.witness (-115 / 192) true)
                                (Tree.witness (-95 / 96) true)))
                            (Tree.witness (-60607241 / 100000000) true))))))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-49 / 64) true))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover2RRLLRLL : Exterior true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover2RRLLRLLTree (by decide +kernel)

private def cover2RRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 55) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (32 / 13) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 29) true)
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 29) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (64 / 57) false)
                        (Tree.witness (-169 / 192) true))
                      (Tree.split
                        (Tree.witness (1) false)
                        (Tree.witness (-175 / 192) true))))
                  (Tree.witness (-5 / 8) true))))
            (Tree.split
              (Tree.witness (1) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 27) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (24 / 11) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 43) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-161 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (192 / 85) true)
              (Tree.split
                (Tree.witness (-167 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 83) true)
                        (Tree.witness (-1) true))
                      (Tree.witness (192 / 85) true))
                    (Tree.witness (-1) true))
                  (Tree.witness (192 / 179) false))))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover2RRLLRLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover2RRLLRLRTree (by decide +kernel)


private theorem cover2RRLLRL : Exterior true false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RRLLRLL) (hr.symm ▸ cover2RRLLRLR)

private def cover2RRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (24 / 19) false)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 163) false)
              (Tree.witness (-25 / 48) true))
            (Tree.witness (192 / 161) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 161) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 64) true)
                    (Tree.split
                      (Tree.witness (-109 / 192) true)
                      (Tree.witness (24 / 19) false)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (192 / 25) false)
                  (Tree.witness (-7 / 12) true))))
            (Tree.witness (192 / 161) false)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 179) false))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-109 / 192) true)
              (Tree.witness (-125 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-53 / 96) true)
                      (Tree.split
                        (Tree.witness (64 / 55) false)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-63 / 64) true)
                            (Tree.witness (-60607241 / 100000000) true)))))
                    (Tree.witness (192 / 25) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-79 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (64 / 7) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (48 / 7) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.split
                  (Tree.witness (96 / 11) false)
                  (Tree.witness (32 / 29) false)))
              (Tree.witness (-151 / 192) true))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover2RRLLRRL : Exterior true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover2RRLLRRLTree (by decide +kernel)

private def cover2RRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (8 / 7) false)
    (Tree.split
      (Tree.witness (-37 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-155 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 163) false)
                        (Tree.witness (-163 / 192) true))
                      (Tree.witness (32 / 29) false))
                    (Tree.witness (8) false))
                  (Tree.witness (63 / 64) false)))
              (Tree.witness (-11 / 12) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 167) false)
                (Tree.witness (192 / 181) false))
              (Tree.witness (-59 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 27) false)
                (Tree.split
                  (Tree.witness (64 / 7) false)
                  (Tree.witness (95 / 96) false)))
              (Tree.witness (-179 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 167) false)
                (Tree.witness (192 / 25) false))
              (Tree.witness (-181 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (91 / 96) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (23 / 24) false)
              (Tree.witness (-89 / 96) true)))))))

private theorem cover2RRLLRRR : Exterior true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover2RRLLRRRTree (by decide +kernel)


private theorem cover2RRLLRR : Exterior true false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RRLLRRL) (hr.symm ▸ cover2RRLLRRR)


private theorem cover2RRLLR : Exterior true false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2RRLLRL) (hr.symm ▸ cover2RRLLRR)

public theorem cover2RRLLR_checked : Exterior true false true (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := cover2RRLLR
private def cover5LLRRRRRLLLRLRRLLLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.witness (11 / 64) false)))
          (Tree.witness (1 / 6) false))
        (Tree.witness (-113 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-113 / 192) true)
          (Tree.witness (11 / 64) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-113 / 192) true))

private theorem cover5LLRRRRRLLLRLRRLLLRRLLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (0), (1 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (0), (1 / 16)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLLLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.witness (-12 / 5) true)))
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-192 / 79) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.witness (96 / 17) true))
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.witness (96 / 17) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 13) true)
            (Tree.witness (1 / 6) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (-192 / 79) true)))
            (Tree.split
              (Tree.witness (-32 / 13) true)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-32 / 13) true))))))
      (Tree.witness (-192 / 79) true))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 17) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.witness (192 / 35) true)
                  (Tree.witness (17 / 96) false)))
              (Tree.witness (96 / 17) true))
            (Tree.witness (11 / 64) false))
          (Tree.witness (192 / 35) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 53) false)
              (Tree.witness (-19 / 32) true))
            (Tree.witness (-115 / 192) true))
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (-192 / 79) true))
              (Tree.witness (96 / 17) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-6 / 5) false)
            (Tree.witness (-19 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 79) true)
              (Tree.witness (16 / 3) true))
            (Tree.split
              (Tree.witness (-192 / 77) true)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (16 / 3) true))))))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRLLLLLRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRLLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-37 / 64) true)))
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.witness (192 / 35) true)))
              (Tree.witness (-192 / 79) true))
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (192 / 35) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.witness (-32 / 13) true)
                    (Tree.witness (1 / 6) false)))
                (Tree.witness (1 / 6) false)))
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-37 / 64) true)
                  (Tree.witness (192 / 35) true))
                (Tree.witness (1 / 6) false))))))
      (Tree.witness (17 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.witness (-32 / 13) true)
          (Tree.split
            (Tree.witness (-12 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.split
                    (Tree.witness (-32 / 13) true)
                    (Tree.witness (-37 / 64) true))))
              (Tree.witness (-19 / 32) true)))))
      (Tree.witness (-192 / 77) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRLLLLLRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRLLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLLLRRLLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-115 / 192) true))
            (Tree.witness (-115 / 192) true))
          (Tree.witness (-115 / 192) true))
        (Tree.witness (192 / 35) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (31 / 192) false)))
            (Tree.witness (96 / 17) true))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.witness (-113 / 192) true))
            (Tree.witness (-7 / 12) true))
          (Tree.witness (-113 / 192) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (16 / 3) true))
                (Tree.witness (11 / 64) false))
              (Tree.witness (-32 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 35) true)))
              (Tree.witness (-29 / 48) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-29 / 48) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRLLLLLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRLLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRLLLLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-15 / 32), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-15 / 32), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLLLLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLLLLRRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRLLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLLLLRR)


private theorem cover5LLRRRRRLLLRLRRLLLRRLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (0), (1 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (0), (1 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (0), (1 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (0), (1 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 6) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (-192 / 77) true)
                (Tree.witness (1 / 6) false)))
            (Tree.witness (31 / 192) false))
          (Tree.witness (-192 / 79) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 35) true)
                    (Tree.split
                      (Tree.witness (16 / 3) true)
                      (Tree.witness (11 / 64) false)))
                  (Tree.witness (192 / 35) true))
                (Tree.witness (11 / 64) false)))
            (Tree.witness (31 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 79) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 35) true)
                      (Tree.split
                        (Tree.witness (11 / 64) false)
                        (Tree.witness (16 / 3) true)))
                    (Tree.witness (-64 / 53) false)))
                (Tree.split
                  (Tree.witness (-32 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (192 / 35) true))
                      (Tree.witness (1 / 6) false))
                    (Tree.witness (-192 / 77) true)))))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.witness (-16 / 13) false)
                (Tree.witness (31 / 192) false))))))
      (Tree.witness (1 / 6) false)))

private theorem cover5LLRRRRRLLLRLRRLLLRRLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (0), (1 / 8)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLLLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (7 / 16), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (7 / 16), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-32 / 13) true)
        (Tree.split
          (Tree.witness (-12 / 5) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-64 / 53) false)
        (Tree.split
          (Tree.witness (-192 / 79) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.witness (31 / 192) false))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRLLLRLRRLLLRRLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLLLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLLR)

private def cover5LLRRRRRLLLRLRRLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 35) true))))
            (Tree.witness (64 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (96 / 17) true)))
              (Tree.witness (-115 / 192) true))
            (Tree.witness (192 / 35) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (96 / 17) true))
                (Tree.witness (1 / 6) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 17) true)
                        (Tree.witness (-96 / 79) false))
                      (Tree.witness (96 / 17) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 35) true)
                        (Tree.split
                          (Tree.witness (-19 / 32) true)
                          (Tree.witness (-192 / 155) false)))
                      (Tree.witness (192 / 35) true))))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (16 / 3) true)
                          (Tree.witness (31 / 192) false))
                        (Tree.witness (-64 / 53) false))
                      (Tree.split
                        (Tree.witness (192 / 35) true)
                        (Tree.witness (-96 / 79) false)))
                    (Tree.witness (1 / 6) false)))))
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (16 / 3) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.witness (-115 / 192) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-192 / 157) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLLLRLRRLLLRRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLLLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLLR)

private def cover5LLRRRRRLLLRLRRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-192 / 79) true)
                        (Tree.witness (-19 / 32) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRLLLRLRRLLLRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLLLRRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLLLRRLR)

public theorem cover5LLRRRRRLLLRLRRLLLRRL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := cover5LLRRRRRLLLRLRRLLLRRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLLTree : Tree :=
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
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-8 / 3) true)))))
              (Tree.witness (-1638027 / 6250000) true)))))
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
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-29 / 48) true))
                  (Tree.witness (-115 / 192) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-13 / 48) true)))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true)))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 18699419) true))))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.split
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
                              (Tree.witness (-1638027 / 6250000) true)))
                          (Tree.witness (-50000000 / 18699419) true))))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLLTree : Tree :=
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
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRLLTree : Tree :=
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
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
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
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-17 / 64) true)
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
              (Tree.witness (-17 / 64) true)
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
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-17 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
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
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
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
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-17 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (71 / 128), (143 / 256), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (71 / 128), (143 / 256), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
              (Tree.witness (-17 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 48) true)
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
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (143 / 256), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (143 / 256), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (71 / 128), (143 / 256), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (143 / 256), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-17 / 64) true))
    (Tree.split
      (Tree.witness (-8 / 3) true)
      (Tree.witness (-17 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (131 / 256), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (131 / 256), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (131 / 256), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (131 / 256), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-101 / 256), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-45 / 256), (-101 / 256), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 64) true)
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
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
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-17 / 64) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-17 / 64) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 48) true)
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
              (Tree.witness (-50000000 / 18699419) true)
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
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (33 / 128), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (71 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (71 / 128), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (65 / 128), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-51 / 128), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-23 / 128), (-11 / 64), (-51 / 128), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (35 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (35 / 64), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (-9 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-53 / 192) true)))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 18699419) true))))))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (33 / 64), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (33 / 64), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLLLLRLRLLL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 48) true)
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-13 / 48) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-64 / 49) false)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-96 / 73) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-96 / 73) false))))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (32 / 7) true)))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-96 / 73) false))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (-96 / 73) false)))
              (Tree.witness (192 / 43) true)))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-64 / 49) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 73) false)
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (-121 / 192) true)))
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-96 / 73) false))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (-96 / 73) false))))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 43) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (41 / 128), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (41 / 128), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-96 / 73) false))))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-96 / 73) false))))
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 43) true))
                (Tree.witness (7 / 48) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-96 / 73) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (192 / 43) true))
                      (Tree.witness (7 / 48) false))
                    (Tree.witness (-96 / 73) false))))
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (7 / 48) false))
              (Tree.witness (-1638027 / 6250000) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-96 / 73) false))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-96 / 73) false))
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (-96 / 73) false)))))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-13 / 48) true)
                      (Tree.witness (-64 / 49) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 43) true)
                        (Tree.witness (-96 / 73) false))
                      (Tree.witness (-96 / 73) false))))))
            (Tree.witness (-64 / 49) false))))
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-13 / 48) true))))))
    (Tree.split
      (Tree.witness (-96 / 73) false)
      (Tree.witness (-13 / 48) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (32 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-192 / 145) false)))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-121 / 192) true))
                    (Tree.witness (-121 / 192) true)))
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (7 / 48) false))
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.split
                        (Tree.witness (192 / 43) true)
                        (Tree.split
                          (Tree.witness (7 / 48) false)
                          (Tree.witness (-1638027 / 6250000) true))))
                    (Tree.witness (32 / 7) true))))))
          (Tree.witness (32 / 7) true)))
      (Tree.witness (192 / 43) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-5 / 8) true))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-41 / 64) true))))
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-13 / 48) true))))
          (Tree.witness (32 / 7) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.witness (-192 / 145) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-192 / 145) false))
            (Tree.witness (-61 / 96) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-96 / 73) false))
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 43) true))
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-53 / 192) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-53 / 192) true))))
          (Tree.witness (192 / 43) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.witness (7 / 48) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (-13 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-121 / 192) true))
                    (Tree.witness (-121 / 192) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-13 / 48) true))
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-13 / 48) true)))))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (7 / 48) false))
              (Tree.witness (-121 / 192) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (7 / 48) false))))
          (Tree.witness (7 / 48) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLLL : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-87 / 256), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-87 / 256), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.witness (7 / 48) false)))
            (Tree.witness (32 / 7) true)))
        (Tree.witness (-13 / 48) true))
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.witness (-13 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (192 / 43) true)))
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-121 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (32 / 7) true))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (192 / 43) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-13 / 48) true))
                (Tree.witness (7 / 48) false))
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.witness (-121 / 192) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.witness (7 / 48) false))
              (Tree.witness (-61 / 96) true)))
          (Tree.witness (7 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.witness (-13 / 48) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLLR : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-87 / 256), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-41 / 256), (-87 / 256), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLL : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 1 = (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-87 / 256), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 1 = (⟨(-21 / 128), (-41 / 256), (-87 / 256), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (9 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-53 / 192) true))
        (Tree.witness (7 / 48) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 64) false)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (7 / 48) false)))
        (Tree.witness (7 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true)))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-61 / 96) true)))
            (Tree.witness (9 / 64) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLR : Exterior false true false (⟨(-41 / 256), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-41 / 256), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 0 = (⟨(-21 / 128), (-41 / 256), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 0 = (⟨(-41 / 256), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLRTree : Tree :=
  (Tree.witness (-53 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (41 / 128), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (41 / 128), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (7 / 48) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (9 / 64) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (9 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (192 / 43) true))
                          (Tree.witness (7 / 48) false))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.split
                        (Tree.witness (7 / 48) false)
                        (Tree.witness (-1638027 / 6250000) true)))))
                (Tree.witness (7 / 48) false)))
            (Tree.witness (7 / 48) false))))
      (Tree.witness (9 / 64) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-13 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-13 / 48) true)))
        (Tree.witness (-96 / 73) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-53 / 192) true))))
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-61 / 96) true)))
              (Tree.witness (-5 / 8) true)))
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-96 / 73) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-13 / 48) true))
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.witness (-13 / 48) true)))
                  (Tree.witness (-121 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true)))))
        (Tree.witness (-121 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true)))
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.witness (7 / 48) false))))
        (Tree.witness (-61 / 96) true))
      (Tree.witness (-61 / 96) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-53 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-121 / 192) true)))
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-121 / 192) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-96 / 73) false)))
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-5 / 8) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-61 / 96) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-121 / 192) true)))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.witness (-9 / 32) true))
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.witness (-9 / 32) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (41 / 128), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (41 / 128), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (9 / 64) false)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-96 / 73) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-96 / 73) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-121 / 192) true)
                      (Tree.witness (-13 / 48) true))
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-96 / 73) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (7 / 48) false))
                  (Tree.witness (-61 / 96) true)))))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (7 / 48) false))
                  (Tree.witness (-96 / 73) false)))
              (Tree.witness (7 / 48) false))))
        (Tree.witness (-96 / 73) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.witness (9 / 64) false)))
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.witness (-41 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (41 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 73) false)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-121 / 192) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-96 / 73) false))))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-13 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (192 / 43) true))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-121 / 192) true)))
      (Tree.witness (192 / 43) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (9 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-121 / 192) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.split
                        (Tree.witness (-121 / 192) true)
                        (Tree.witness (7 / 48) false)))
                    (Tree.witness (32 / 7) true))))
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (192 / 43) true))
                  (Tree.witness (9 / 64) false)))))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.witness (32 / 7) true)))))
        (Tree.witness (7 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-121 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (192 / 43) true))))))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-13 / 48) true)))
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-61 / 96) true)))))
        (Tree.witness (192 / 43) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (192 / 43) true)))
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true)))
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.split
                        (Tree.witness (-192 / 145) false)
                        (Tree.witness (-121 / 192) true)))
                    (Tree.witness (7 / 48) false))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true))))
        (Tree.witness (-61 / 96) true))
      (Tree.witness (-61 / 96) true))
    (Tree.witness (-41 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (41 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (41 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-13 / 48) true)))
              (Tree.witness (192 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-53 / 192) true))
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-53 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-192 / 145) false)
                    (Tree.witness (-13 / 48) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-13 / 48) true)))
              (Tree.split
                (Tree.witness (192 / 43) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-13 / 48) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true))
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-53 / 192) true)))))))
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-53 / 192) true)))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true)))
          (Tree.witness (-13 / 48) true))))
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.witness (192 / 43) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRRL : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-13 / 48) true))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-61 / 96) true))
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (7 / 48) false)))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-61 / 96) true)))
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-53 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-5 / 8) true))
            (Tree.witness (-121 / 192) true)))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-61 / 96) true)))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-61 / 96) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.witness (192 / 43) true)))
      (Tree.witness (-61 / 96) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRRR : Exterior false true false (⟨(-41 / 256), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-41 / 256), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-41 / 256), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) 0 = (⟨(-41 / 256), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (41 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (41 / 128), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (85 / 128), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (85 / 128), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (71 / 128), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (71 / 128), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-43 / 128), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-43 / 128), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-53 / 192) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRL_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (43 / 64), (5 / 16), (11 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLRLRL

end CFM.Six.PhaseCover
