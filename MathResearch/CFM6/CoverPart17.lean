module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0RRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25 / 48) false))
            (Tree.witness (-73 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (29 / 64) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-149 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (43 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (89 / 192) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (192 / 107) false))
              (Tree.witness (-191 / 192) true)))
          (Tree.witness (83 / 192) false))
        (Tree.split
          (Tree.witness (-11 / 12) true)
          (Tree.split
            (Tree.witness (77 / 192) false)
            (Tree.witness (-151 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (95 / 192) false)
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.witness (49 / 96) false)))
          (Tree.split
            (Tree.witness (43 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (85 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 24) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (83 / 192) false)))))
        (Tree.witness (-25 / 32) true))
      (Tree.split
        (Tree.witness (89 / 192) false)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (19 / 48) false)
            (Tree.witness (-47 / 48) true))))))

private theorem cover0RRRRLL : Exterior true true true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover0RRRRLLTree (by decide +kernel)

private def cover0RRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-49 / 64) true)
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-13 / 96) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-17 / 96) false)
                (Tree.witness (-41 / 48) true))))))
      (Tree.witness (-79 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-15 / 16) true)
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 64) false)
            (Tree.witness (29 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15 / 32) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-9 / 64) false)
                          (Tree.witness (-17 / 24) true))
                        (Tree.witness (192 / 101) false))
                      (Tree.split
                        (Tree.witness (-29 / 192) false)
                        (Tree.witness (-1) true))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-29 / 48) true)
                      (Tree.witness (-1 / 6) false))
                    (Tree.witness (-5 / 32) false)))
                (Tree.witness (-127 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 13) false)
                  (Tree.split
                    (Tree.witness (83 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-7 / 48) false)
                          (Tree.witness (5 / 12) false))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (96 / 49) false)
                            (Tree.witness (-7 / 48) false))
                          (Tree.witness (79 / 192) false)))
                      (Tree.split
                        (Tree.witness (-31 / 192) false)
                        (Tree.split
                          (Tree.witness (-5 / 32) false)
                          (Tree.witness (83 / 192) false))))))
                (Tree.split
                  (Tree.witness (-31 / 32) true)
                  (Tree.witness (5 / 12) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.witness (-35 / 192) false))
                (Tree.witness (-173 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (7 / 16) false)
                    (Tree.witness (-31 / 192) false)))
                (Tree.split
                  (Tree.witness (-1) true)
                  (Tree.split
                    (Tree.witness (-25 / 32) true)
                    (Tree.witness (-31 / 32) true))))))))
      (Tree.witness (-161 / 192) true)))

private theorem cover0RRRRLRL : Exterior true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover0RRRRLRLTree (by decide +kernel)

private def cover0RRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-91 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-95 / 96) true)
                  (Tree.witness (-19 / 96) false))
                (Tree.witness (-57 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 192) false)
                (Tree.witness (-77 / 96) true))
              (Tree.witness (29 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 24) false)
              (Tree.split
                (Tree.witness (-3 / 16) false)
                (Tree.witness (-11 / 12) true)))
            (Tree.split
              (Tree.witness (-13 / 64) false)
              (Tree.split
                (Tree.witness (-35 / 192) false)
                (Tree.witness (-31 / 32) true))))))
      (Tree.witness (-43 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-1) true)
        (Tree.split
          (Tree.witness (43 / 96) false)
          (Tree.witness (-1) true)))
      (Tree.witness (-1) true)))

private theorem cover0RRRRLRR : Exterior true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover0RRRRLRRTree (by decide +kernel)


private theorem cover0RRRRLR : Exterior true true true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0RRRRLRL) (hr.symm ▸ cover0RRRRLRR)


private theorem cover0RRRRL : Exterior true true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover0RRRRLL) (hr.symm ▸ cover0RRRRLR)

private def cover0RRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-29 / 48) true)
          (Tree.witness (-137 / 192) true)))
      (Tree.split
        (Tree.witness (-59 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (37 / 96) false))
                (Tree.witness (27 / 64) false)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.witness (17 / 48) false)
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-37 / 192) false)
                    (Tree.witness (-67 / 96) true)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-149 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 192) false)
          (Tree.witness (-155 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 12) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (71 / 192) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 64) false)
                    (Tree.witness (-25 / 32) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (19 / 48) false)
                      (Tree.witness (-13 / 64) false))
                    (Tree.witness (71 / 192) false))))
              (Tree.witness (-5 / 24) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-19 / 24) true)))))

private theorem cover0RRRRR : Exterior true true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover0RRRRRTree (by decide +kernel)


private theorem cover0RRRR : Exterior true true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover0RRRRL) (hr.symm ▸ cover0RRRRR)

public theorem cover0RRRR_checked : Exterior true true true (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover0RRRR
private def cover5LLRRRRRLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 12) true)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 7) true)
                    (Tree.split
                      (Tree.witness (-1 / 2) true)
                      (Tree.split
                        (Tree.witness (-109 / 192) true)
                        (Tree.witness (192 / 31) true))))
                  (Tree.witness (48 / 7) true)))
              (Tree.witness (192 / 31) true)))
          (Tree.split
            (Tree.witness (-47 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 48) true)
                      (Tree.split
                        (Tree.witness (-109 / 192) true)
                        (Tree.witness (64 / 11) true)))
                    (Tree.witness (-9 / 16) true))
                  (Tree.witness (-35 / 64) true))
                (Tree.witness (-107 / 192) true))
              (Tree.witness (-83 / 192) true))))
        (Tree.split
          (Tree.witness (64 / 9) true)
          (Tree.witness (-91 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-15 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 29) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (192 / 31) true)))
                    (Tree.witness (-13 / 24) true))
                  (Tree.split
                    (Tree.witness (48 / 7) true)
                    (Tree.witness (-55 / 96) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (192 / 31) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 24) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true)))
                    (Tree.witness (-91 / 192) true))
                  (Tree.split
                    (Tree.witness (192 / 31) true)
                    (Tree.witness (-97 / 192) true))))))
          (Tree.witness (-97 / 192) true))
        (Tree.split
          (Tree.witness (6) true)
          (Tree.witness (-35 / 64) true))))
    (Tree.witness (-11 / 32) true))

private theorem cover5LLRRRRRLLLRLRL : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover5LLRRRRRLLLRLRLTree (by decide +kernel)

public theorem cover5LLRRRRRLLLRLRL_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRLLLRLRL
private def cover5LLRRRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (6) true)
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRLLLRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5LLRRRRRLLLRRTree (by decide +kernel)

public theorem cover5LLRRRRRLLLRR_checked : Exterior false true false (⟨(-1 / 4), (0), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := cover5LLRRRRRLLLRR
private def cover5LLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (24 / 13) false)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 17) false)
        (Tree.witness (-17 / 48) true))
      (Tree.witness (96 / 53) false)))

private theorem cover5LLRRRRRLLR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover5LLRRRRRLLRTree (by decide +kernel)

public theorem cover5LLRRRRRLLR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := cover5LLRRRRRLLR
private def cover5LLRRRRRLRLLLRLLRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-43 / 192) true)
            (Tree.witness (6) true))
          (Tree.split
            (Tree.witness (-43 / 192) true)
            (Tree.witness (64 / 11) true))))
      (Tree.witness (17 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 53) false)
          (Tree.witness (17 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 13) true)
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.witness (-96 / 79) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 64) true)
              (Tree.witness (-32 / 13) true))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.witness (35 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 53) false)
                  (Tree.witness (192 / 35) true))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.witness (-16 / 13) false)
                    (Tree.witness (35 / 192) false))))))))
      (Tree.split
        (Tree.witness (1 / 6) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 32) true)
            (Tree.split
              (Tree.witness (-5 / 24) true)
              (Tree.witness (-192 / 157) false)))
          (Tree.witness (11 / 64) false)))))

private theorem cover5LLRRRRRLRLLLRLLRLLLLLL : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-7 / 16), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-7 / 16), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRRLRLLLRLLRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 11) true)
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.witness (192 / 35) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 79) false)
            (Tree.split
              (Tree.witness (192 / 31) true)
              (Tree.witness (-192 / 161) false)))
          (Tree.split
            (Tree.witness (3 / 16) false)
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (-64 / 53) false))))
        (Tree.split
          (Tree.witness (96 / 17) true)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.witness (96 / 17) true))))
            (Tree.witness (6) true))))
      (Tree.split
        (Tree.witness (17 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (11 / 64) false))
              (Tree.witness (-16 / 13) false))
            (Tree.split
              (Tree.witness (64 / 11) true)
              (Tree.witness (-192 / 155) false)))
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.witness (1 / 6) false))))))))

private theorem cover5LLRRRRRLRLLLRLLRLLLLLR : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-7 / 16), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-5 / 16), (-7 / 16), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRRLRLLLRLLRLLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLRLLLLL : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-7 / 16), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-3 / 8), (-5 / 16), (-7 / 16), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLLLLLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLLLLLR)

private def cover5LLRRRRRLRLLLRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 6) false)
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (-48 / 19) true))
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.split
                      (Tree.witness (192 / 35) true)
                      (Tree.witness (11 / 64) false)))
                  (Tree.witness (1 / 6) false))))
            (Tree.witness (31 / 192) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (17 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.witness (11 / 64) false)))
              (Tree.witness (64 / 11) true))
            (Tree.witness (11 / 64) false)))
        (Tree.witness (31 / 192) false))))

private theorem cover5LLRRRRRLRLLLRLLRLLLLR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 1 cover5LLRRRRRLRLLLRLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLRLLLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 0 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLLLLR)

private def cover5LLRRRRRLRLLLRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 48) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.split
                (Tree.witness (-41 / 192) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 4) true)
                (Tree.split
                  (Tree.witness (-23 / 96) true)
                  (Tree.split
                    (Tree.witness (192 / 35) true)
                    (Tree.witness (-15 / 64) true))))
              (Tree.split
                (Tree.witness (-47 / 192) true)
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-11 / 48) true)))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-15 / 64) true)))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (192 / 35) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-11 / 48) true)
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-43 / 192) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (1 / 6) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLLLRLLRLLLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLLLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLRLLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLLLR)

private def cover5LLRRRRRLRLLLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (11 / 64) false)
    (Tree.split
      (Tree.witness (-5 / 24) true)
      (Tree.split
        (Tree.witness (-47 / 192) true)
        (Tree.split
          (Tree.witness (-11 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1 / 4) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRLRLLLRLLRLLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLLLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLLR)

private def cover5LLRRRRRLRLLLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-192 / 157) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.split
              (Tree.witness (-192 / 157) false)
              (Tree.split
                (Tree.witness (-192 / 77) true)
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (-96 / 79) false)))))
          (Tree.witness (11 / 64) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 79) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 155) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 17) true)
                    (Tree.split
                      (Tree.witness (11 / 64) false)
                      (Tree.witness (96 / 17) true)))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (31 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (17 / 96) false)
                          (Tree.witness (96 / 17) true))
                        (Tree.witness (31 / 192) false)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-96 / 79) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 35) true)
                    (Tree.witness (31 / 192) false))
                  (Tree.witness (-16 / 13) false)))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-96 / 77) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRLRLLLRLLRLRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRLRLLLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 19) true)
              (Tree.witness (96 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (192 / 35) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 51) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 155) false)
                    (Tree.witness (-11 / 48) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-23 / 96) true)))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (192 / 37) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.witness (192 / 109) false)
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.witness (-96 / 37) true)))

private theorem cover5LLRRRRRLRLLLRLLRLRLRL : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLLLRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (-1 / 4) true))
                (Tree.witness (-96 / 37) true))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-48 / 19) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-48 / 19) true)
                      (Tree.witness (192 / 37) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (-192 / 77) true))
                      (Tree.split
                        (Tree.witness (11 / 64) false)
                        (Tree.split
                          (Tree.witness (16 / 3) true)
                          (Tree.witness (1 / 6) false)))))
                  (Tree.witness (-47 / 192) true))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (-1 / 4) true)))
              (Tree.witness (-64 / 25) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 37) true)
          (Tree.split
            (Tree.witness (-11 / 48) true)
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-64 / 25) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRLRLLLRLLRLRLRRL : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLLLRLLRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLRLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 157) false)
              (Tree.witness (16 / 3) true))
            (Tree.witness (-64 / 51) false)))
        (Tree.witness (16 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (192 / 35) true))
                (Tree.witness (31 / 192) false))
              (Tree.witness (16 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 155) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 3) true)
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (16 / 3) true)))
                    (Tree.witness (-192 / 157) false))
                  (Tree.witness (192 / 37) true)))
              (Tree.witness (192 / 37) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 13) false)
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 25) true)
                  (Tree.witness (192 / 37) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (16 / 3) true)
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.witness (-47 / 192) true)))
                    (Tree.witness (-64 / 25) true))
                  (Tree.witness (96 / 19) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 155) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 64) false)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (192 / 35) true)))
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.witness (96 / 19) true))

private theorem cover5LLRRRRRLRLLLRLLRLRLRRRLL : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLLLRLLRLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 19) false)
                (Tree.witness (1 / 6) false))
              (Tree.witness (-43 / 192) true))
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (-23 / 96) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 35) true)
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (-24 / 19) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 96) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 37) true)
                  (Tree.split
                    (Tree.witness (96 / 19) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-24 / 19) false)))))
            (Tree.witness (1 / 6) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 37) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (96 / 19) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (96 / 19) true))
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 4) true)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-47 / 192) true)
        (Tree.witness (64 / 13) true))))

private theorem cover5LLRRRRRLRLLLRLLRLRLRRRLR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLLLRLLRLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLRLRLRRRL : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (9 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (9 / 16), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLRLRRRLR)

private def cover5LLRRRRRLRLLLRLLRLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 51) false)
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
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-96 / 37) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (-192 / 151) false))))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 18699419) true))
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRLRLLLRLLRLRLRRRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLLLRLLRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLRLRLRRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLRLRRRR)


private theorem cover5LLRRRRRLRLLLRLLRLRLRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-5 / 16), (-1 / 4), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLRLRRR)


private theorem cover5LLRRRRRLRLLLRLLRLRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-5 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-5 / 16), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLRLRR)


private theorem cover5LLRRRRRLRLLLRLLRLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLRLR)

private def cover5LLRRRRRLRLLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.witness (11 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 192) true)
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-7 / 32) true))
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-15 / 64) true)))
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-15 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (1 / 6) false))
              (Tree.witness (-47 / 192) true)))
          (Tree.witness (-50000000 / 18699419) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-43 / 192) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 32) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-11 / 48) true)
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.split
                    (Tree.witness (-47 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-47 / 192) true)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (-23 / 96) true))))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-47 / 192) true)))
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
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-47 / 192) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1 / 4) true)))
                    (Tree.witness (-50000000 / 38852541) false)))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-47 / 192) true)
                  (Tree.split
                    (Tree.witness (-11 / 48) true)
                    (Tree.witness (-50000000 / 38852541) false))))))))))

private theorem cover5LLRRRRRLRLLLRLLRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLRR)


private theorem cover5LLRRRRRLRLLLRLLRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRLR)

private def cover5LLRRRRRLRLLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 31) true)
            (Tree.split
              (Tree.witness (6) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (11 / 64) false)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (6) true))
                  (Tree.witness (1 / 6) false))
                (Tree.witness (64 / 11) true))))
          (Tree.witness (192 / 31) true))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 17) true)
            (Tree.split
              (Tree.witness (192 / 35) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (16 / 3) true))))
          (Tree.witness (6) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 6) false)
                      (Tree.witness (-24 / 19) false))
                    (Tree.witness (96 / 17) true))
                  (Tree.witness (31 / 192) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.witness (96 / 17) true)
              (Tree.witness (11 / 64) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (12 / 7) false)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 3) true)
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRLRLLLRLLRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (96 / 17) true))
          (Tree.witness (-96 / 77) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 31) true)
          (Tree.split
            (Tree.witness (-16 / 13) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 79) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.witness (-96 / 77) false))
                (Tree.witness (64 / 11) true))))
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 35) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-64 / 51) false))))))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 11) true)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (96 / 17) true)))
        (Tree.witness (-24 / 19) false))))

private theorem cover5LLRRRRRLRLLLRLLRRRLL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRLRLLLRLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (16 / 3) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (64 / 13) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.witness (-192 / 151) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLLLRLLRRRLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLLLRLLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLRRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRRRLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRRRLR)

private def cover5LLRRRRRLRLLLRLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (192 / 37) true))
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (11 / 64) false))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false))))

private theorem cover5LLRRRRRLRLLLRLLRRRRL : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRLRLLLRLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (16 / 3) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (192 / 37) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (48 / 29) false)))
      (Tree.witness (-50000000 / 38852541) false))
    (Tree.split
      (Tree.witness (96 / 19) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (-64 / 49) false))))

private theorem cover5LLRRRRRLRLLLRLLRRRRRL : Exterior false true false (⟨(-3 / 8), (-5 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-5 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLLLRLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (16 / 3) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (192 / 37) true)
              (Tree.witness (15679283 / 100000000) false)))))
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
          (Tree.witness (25000000 / 5300587) true))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 192) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-15 / 64) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRLRLLLRLLRRRRRRLL : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLLLRLLRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLLLRLLRRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 96) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 4) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRLRLLLRLLRRRRRRLR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLLLRLLRRRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLRRRRRRL : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (3 / 8), (7 / 16), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (7 / 16), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRRRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRRRRRRLR)

private def cover5LLRRRRRLRLLLRLLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 6) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.witness (-50000000 / 38852541) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLLLRLLRRRRRRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 16), (-1 / 4), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLLLRLLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLLLRLLRRRRRR : Exterior false true false (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-5 / 16), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-5 / 16), (-1 / 4), (-5 / 16), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRRRRRRR)


private theorem cover5LLRRRRRLRLLLRLLRRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-3 / 8), (-5 / 16), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-5 / 16), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRRRRRR)


private theorem cover5LLRRRRRLRLLLRLLRRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRRRRR)


private theorem cover5LLRRRRRLRLLLRLLRRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (5 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (5 / 8), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRRRR)


private theorem cover5LLRRRRRLRLLLRLLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (3 / 8), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (3 / 8), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRRL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRRR)


private theorem cover5LLRRRRRLRLLLRLLR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 1 = (⟨(-3 / 8), (-1 / 4), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRLRLLLRLLRR)

public theorem cover5LLRRRRRLRLLLRLLR_checked : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLLLRLLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-5 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-59 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-19 / 64) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-5 / 8) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-29 / 96) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRLTree : Tree :=
  (Tree.witness (-31 / 48) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-64 / 49) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (-192 / 145) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-5 / 8) true))
          (Tree.witness (-29 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 145) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-41 / 64) true))
              (Tree.witness (-41 / 64) true)))
          (Tree.witness (-19 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-7 / 24) true))
        (Tree.witness (-4 / 3) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-29 / 96) true)))
                (Tree.witness (-61 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-41 / 64) true))))
        (Tree.split
          (Tree.witness (-61 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 96) true)
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-4 / 3) false)
                      (Tree.witness (-41 / 64) true))
                    (Tree.witness (-19 / 64) true)))
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-7 / 24) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-29 / 96) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 96) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-19 / 64) true)))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-19 / 64) true))
        (Tree.split
          (Tree.witness (-41 / 64) true)
          (Tree.witness (-7 / 24) true)))
      (Tree.witness (-121 / 192) true))
    (Tree.witness (-121 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-11 / 32), (-5 / 16), (19 / 32), (5 / 8), (5 / 8), (11 / 16), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRLRRRR
private def cover5LLRRRRRRRLRLLRRRRLLLTree : Tree :=
  (Tree.witness (25 / 192) false)

private theorem cover5LLRRRRRRRLRLLRRRRLLL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-55 / 192) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (1 / 8) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (1 / 8) false))))
                    (Tree.witness (23 / 192) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (23 / 192) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (23 / 192) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRLLRRRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (23 / 192) false)))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (192 / 43) true))
              (Tree.witness (1 / 8) false))))
        (Tree.witness (7 / 64) false))
      (Tree.witness (-19 / 64) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-19 / 64) true)))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (25 / 192) false)
      (Tree.witness (-19 / 64) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-19 / 64) true)))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 8) false)
              (Tree.witness (-7 / 24) true))
            (Tree.witness (1 / 8) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-127 / 192) true)))
                (Tree.witness (25 / 192) false)))
            (Tree.witness (25 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.witness (25 / 192) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.witness (1 / 8) false))
                    (Tree.witness (-2 / 3) true)))
                (Tree.witness (-31 / 48) true)))
            (Tree.witness (1 / 8) false))
          (Tree.witness (-127 / 192) true)))
      (Tree.witness (1 / 8) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-21 / 32) true)))
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-127 / 192) true)))
              (Tree.witness (-5 / 16) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.witness (-125 / 192) true)
                      (Tree.witness (-55 / 192) true))))
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-21 / 32) true)))
              (Tree.witness (-59 / 192) true)))))
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-5 / 16) true))
            (Tree.witness (25 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.witness (-29 / 96) true)))))))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (23 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (1 / 8) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-55 / 192) true))))
      (Tree.witness (1 / 8) false)))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLLR)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.witness (64 / 15) true))
              (Tree.witness (23 / 192) false)))
          (Tree.witness (48 / 11) true))
        (Tree.witness (23 / 192) false))
      (Tree.split
        (Tree.witness (64 / 15) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-19 / 64) true))
              (Tree.witness (1 / 8) false)))
          (Tree.witness (48 / 11) true))))
    (Tree.split
      (Tree.witness (23 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (1 / 8) false)))
          (Tree.witness (64 / 15) true))
        (Tree.witness (23 / 192) false))))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLLTree : Tree :=
  (Tree.witness (-127 / 192) true)

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-2 / 3) true)))
          (Tree.witness (-19 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-19 / 64) true))))
              (Tree.witness (64 / 15) true))
            (Tree.split
              (Tree.witness (25 / 192) false)
              (Tree.witness (-127 / 192) true)))
          (Tree.witness (-19 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-127 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-21 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.split
                    (Tree.witness (-43 / 64) true)
                    (Tree.witness (-7 / 24) true)))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-43 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (-2 / 3) true)))))))
    (Tree.split
      (Tree.witness (48 / 11) true)
      (Tree.split
        (Tree.witness (-125 / 192) true)
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.witness (64 / 15) true)))))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLRL : Exterior false true false (⟨(-1 / 8), (-7 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-7 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-2 / 3) true))))
        (Tree.split
          (Tree.witness (-127 / 192) true)
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.witness (23 / 192) false))))
      (Tree.split
        (Tree.witness (-21 / 32) true)
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-43 / 64) true))
            (Tree.witness (-43 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-127 / 192) true)
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.witness (64 / 15) true)))
      (Tree.witness (-131 / 192) true)))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLRR : Exterior false true false (⟨(-7 / 64), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 64), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-7 / 64), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 = (⟨(-7 / 64), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRLR)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 8) false)
      (Tree.witness (-131 / 192) true))
    (Tree.witness (-11 / 16) true))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-43 / 64) true)
                      (Tree.witness (64 / 15) true))
                    (Tree.witness (1 / 8) false))))
              (Tree.witness (23 / 192) false))
            (Tree.witness (-19 / 64) true))
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.witness (-19 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-43 / 64) true)
                      (Tree.witness (-7 / 24) true))
                    (Tree.witness (1 / 8) false))
                  (Tree.witness (-2 / 3) true))
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-2 / 3) true))
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-127 / 192) true)))))
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.witness (25 / 192) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.witness (1 / 8) false)
            (Tree.witness (96 / 23) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.witness (-2 / 3) true)))
          (Tree.split
            (Tree.witness (-65 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-65 / 96) true)
                      (Tree.witness (-7 / 24) true))
                    (Tree.split
                      (Tree.witness (-43 / 64) true)
                      (Tree.witness (-7 / 24) true))))
                (Tree.witness (64 / 15) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.witness (-43 / 64) true))
                (Tree.witness (-65 / 96) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (23 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-131 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-2 / 3) true))
              (Tree.witness (-2 / 3) true)))
          (Tree.witness (23 / 192) false)))
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.witness (-65 / 96) true))))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRRR)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (25 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (25 / 32), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (19 / 32), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (19 / 32), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLLR)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 8) false)
    (Tree.split
      (Tree.witness (23 / 192) false)
      (Tree.split
        (Tree.witness (-127 / 192) true)
        (Tree.witness (11 / 96) false))))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLLR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRLLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLLR)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-61 / 192) true)
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (64 / 15) true)))
          (Tree.witness (-21 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.split
                        (Tree.witness (-29 / 96) true)
                        (Tree.witness (64 / 15) true)))
                    (Tree.witness (-5 / 16) true)))))
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (-2 / 3) true))
                    (Tree.witness (-59 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 64) true)
                        (Tree.witness (64 / 15) true))
                      (Tree.witness (23 / 192) false))
                    (Tree.witness (-59 / 192) true))))))
          (Tree.witness (-31 / 96) true)))))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRLLRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-5 / 16) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 16) true)
              (Tree.witness (48 / 11) true))
            (Tree.witness (23 / 192) false))
          (Tree.witness (-21 / 64) true))
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.witness (-31 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-29 / 96) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (23 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.witness (11 / 96) false))
                (Tree.witness (-131 / 192) true))))
          (Tree.witness (-31 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 96) false)
                    (Tree.witness (-59 / 192) true))
                  (Tree.witness (11 / 96) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.witness (1 / 8) false))))
            (Tree.witness (11 / 96) false))
          (Tree.witness (-61 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRLR)

private def cover5LLRRRRRRRLRLLRRRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.split
                    (Tree.witness (1 / 8) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-65 / 96) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (1 / 8) false)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (-43 / 64) true)
                                  (Tree.witness (-7 / 24) true))
                                (Tree.witness (1 / 8) false)))
                            (Tree.split
                              (Tree.witness (25 / 192) false)
                              (Tree.witness (-2 / 3) true)))
                          (Tree.witness (23 / 192) false)))
                      (Tree.witness (23 / 192) false))))
                (Tree.witness (11 / 96) false)))
            (Tree.witness (11 / 96) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-7 / 24) true)
                          (Tree.split
                            (Tree.witness (-29 / 96) true)
                            (Tree.witness (96 / 23) true)))
                        (Tree.witness (-59 / 192) true))
                      (Tree.witness (-55 / 192) true))))
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (23 / 192) false)
                        (Tree.witness (-59 / 192) true))
                      (Tree.witness (1 / 8) false)))))
              (Tree.witness (-61 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (11 / 96) false))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.split
          (Tree.witness (1 / 8) false)
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.witness (-5 / 16) true))
            (Tree.witness (11 / 96) false))))))

private theorem cover5LLRRRRRRRLRLLRRRRLLRLRRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (13 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (13 / 16), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRRR)


private theorem cover5LLRRRRRRRLRLLRRRRLLRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (9 / 16), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLRRRRLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-5 / 16), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-5 / 16), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRLR)

private def cover5LLRRRRRRRLRLLRRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-5 / 16) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (7 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.witness (-65 / 192) true))
                  (Tree.witness (7 / 64) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 48) false)
                    (Tree.witness (-61 / 192) true))
                  (Tree.witness (5 / 48) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.split
                      (Tree.witness (-61 / 192) true)
                      (Tree.witness (11 / 96) false)))
                  (Tree.witness (11 / 96) false))))
            (Tree.witness (19 / 192) false)))
        (Tree.witness (5 / 48) false))))

private theorem cover5LLRRRRRRRLRLLRRRRLLRR : Exterior false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRLLRRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRLLR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLRR)


private theorem cover5LLRRRRRRRLRLLRRRRLL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLLR)

private def cover5LLRRRRRRRLRLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (11 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (5 / 48) false)))
            (Tree.witness (5 / 48) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLRRRRLR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRLLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLRRRRL : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (7 / 8), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLRRRRLR)

public theorem cover5LLRRRRRRRLRLLRRRRL_checked : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRLLRRRRL

end CFM.Six.PhaseCover
