module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 61) true)
        (Tree.split
          (Tree.witness (-83 / 96) true)
          (Tree.witness (192) false)))
      (Tree.witness (96 / 35) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 31) true)
              (Tree.witness (-23 / 24) true))
            (Tree.witness (-59 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 19) true)
              (Tree.witness (-1) true))
            (Tree.witness (-23 / 24) true)))
        (Tree.witness (-1) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 35) true)
            (Tree.split
              (Tree.witness (48 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 43) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 73) true)
                      (Tree.witness (-187 / 192) true))
                    (Tree.witness (-95 / 96) true)))
                (Tree.witness (96 / 37) true))))
          (Tree.witness (96 / 35) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 23) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (48 / 19) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-179 / 192) true)
                (Tree.witness (192 / 73) true))
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (32 / 13) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 53) false)
                      (Tree.split
                        (Tree.witness (192 / 77) true)
                        (Tree.split
                          (Tree.witness (-1) true)
                          (Tree.witness (192 / 83) true))))
                    (Tree.witness (192 / 77) true))))))
          (Tree.split
            (Tree.witness (192 / 71) true)
            (Tree.split
              (Tree.witness (64 / 23) true)
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (96 / 37) true))))))))

private theorem cover2RRLLLLRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover2RRLLLLRLTree (by decide +kernel)

private def cover2RRLLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-167 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 16) true)
            (Tree.witness (192 / 71) true))
          (Tree.witness (-13 / 16) true))
        (Tree.split
          (Tree.witness (192 / 67) true)
          (Tree.witness (-151 / 192) true)))
      (Tree.witness (-149 / 192) true)))

private theorem cover2RRLLLLRRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover2RRLLLLRRLTree (by decide +kernel)

private def cover2RRLLLLRRRLTree : Tree :=
  (Tree.witness (-187 / 192) true)

private theorem cover2RRLLLLRRRL : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 0 cover2RRLLLLRRRLTree (by decide +kernel)

private def cover2RRLLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 11) true)
                (Tree.witness (-59 / 64) true))
              (Tree.witness (48 / 17) true))
            (Tree.witness (-181 / 192) true))
          (Tree.witness (64 / 25) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 73) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (64 / 57) false)))
                (Tree.witness (-63 / 64) true))
              (Tree.split
                (Tree.witness (64 / 25) true)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.witness (64 / 57) false)
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 79) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-95 / 96) true)
                    (Tree.witness (192 / 77) true))
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (192 / 169) false))))
              (Tree.witness (192 / 79) true)))))
      (Tree.split
        (Tree.witness (-83 / 96) true)
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 32) true)
                    (Tree.witness (48 / 41) false))
                  (Tree.split
                    (Tree.witness (-191 / 192) true)
                    (Tree.witness (48 / 43) false)))
                (Tree.witness (-31 / 32) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 13) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (47 / 48) false)))
                (Tree.witness (-191 / 192) true)))
            (Tree.witness (-31 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 35) true)
        (Tree.split
          (Tree.witness (-47 / 48) true)
          (Tree.witness (64 / 25) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (48 / 19) true)
            (Tree.witness (-181 / 192) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 79) true)
                (Tree.witness (-1) true))
              (Tree.split
                (Tree.witness (64 / 25) true)
                (Tree.witness (-1) true)))
            (Tree.witness (-1) true))))))

private theorem cover2RRLLLLRRRRL : Exterior true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover2RRLLLLRRRRLTree (by decide +kernel)

private def cover2RRLLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-191 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-163 / 192) true)
              (Tree.witness (96 / 37) true))
            (Tree.witness (-175 / 192) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 77) true)
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (64 / 27) true)))
                (Tree.witness (-47 / 48) true))
              (Tree.split
                (Tree.witness (192 / 77) true)
                (Tree.witness (-1) true)))
            (Tree.witness (-191 / 192) true))))
      (Tree.witness (-31 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.witness (96 / 37) true))
        (Tree.witness (-185 / 192) true))
      (Tree.witness (-1) true)))

private theorem cover2RRLLLLRRRRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 1 cover2RRLLLLRRRRRTree (by decide +kernel)


private theorem cover2RRLLLLRRRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(0), (1 / 4), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover2RRLLLLRRRRL) (hr.symm ▸ cover2RRLLLLRRRRR)


private theorem cover2RRLLLLRRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover2RRLLLLRRRL) (hr.symm ▸ cover2RRLLLLRRRR)


private theorem cover2RRLLLLRR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover2RRLLLLRRL) (hr.symm ▸ cover2RRLLLLRRR)


private theorem cover2RRLLLLR : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLRL) (hr.symm ▸ cover2RRLLLLRR)

public theorem cover2RRLLLLR_checked : Exterior true false true (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover2RRLLLLR
private def cover5LLRRRRLLLLRRRRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-49 / 192) true)))
              (Tree.witness (-192 / 83) true))
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.witness (6) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (17 / 96) false)))
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (6) true))
                (Tree.witness (11 / 64) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (35 / 192) false)
        (Tree.witness (-1 / 4) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 83) true)
          (Tree.split
            (Tree.witness (-16 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 41) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-16 / 7) true)
                      (Tree.split
                        (Tree.witness (192 / 31) true)
                        (Tree.witness (-192 / 83) true)))
                    (Tree.split
                      (Tree.witness (-192 / 83) true)
                      (Tree.split
                        (Tree.witness (64 / 11) true)
                        (Tree.witness (-192 / 83) true)))))
                (Tree.witness (-64 / 27) true))
              (Tree.witness (-16 / 7) true))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 27) true)))))
      (Tree.split
        (Tree.witness (-96 / 41) true)
        (Tree.split
          (Tree.witness (-12 / 5) true)
          (Tree.split
            (Tree.witness (-1 / 4) true)
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.witness (-96 / 41) true)))))))

private theorem cover5LLRRRRLLLLRRRRLLRLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRLLLLRRRRLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 31) true)
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.witness (11 / 64) false)))
          (Tree.witness (32 / 5) true)))
      (Tree.witness (192 / 31) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (3 / 16) false)
          (Tree.witness (6) true))
        (Tree.witness (31 / 192) false))
      (Tree.split
        (Tree.witness (6) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 96) true)
            (Tree.split
              (Tree.witness (6) true)
              (Tree.witness (11 / 64) false)))
          (Tree.witness (6) true)))))

private theorem cover5LLRRRRLLLLRRRRLLRLLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (5 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (5 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 cover5LLRRRRLLLLRRRRLLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (6) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-16 / 7) true)
                (Tree.witness (192 / 31) true))
              (Tree.witness (3 / 16) false))
            (Tree.witness (6) true)))
        (Tree.witness (-96 / 41) true))
      (Tree.split
        (Tree.witness (192 / 31) true)
        (Tree.split
          (Tree.witness (6) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 83) true)
                (Tree.witness (-107 / 192) true))
              (Tree.witness (-109 / 192) true))
            (Tree.witness (64 / 11) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.witness (-192 / 83) true))
                (Tree.witness (192 / 31) true))
              (Tree.witness (11 / 64) false))
            (Tree.witness (64 / 11) true))
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-96 / 41) true))
                (Tree.witness (6) true))
              (Tree.witness (11 / 64) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 83) true)
                (Tree.split
                  (Tree.witness (192 / 31) true)
                  (Tree.witness (-13 / 24) true)))
              (Tree.split
                (Tree.witness (-96 / 41) true)
                (Tree.split
                  (Tree.witness (64 / 11) true)
                  (Tree.witness (-109 / 192) true)))))
          (Tree.split
            (Tree.witness (-96 / 41) true)
            (Tree.split
              (Tree.witness (-96 / 41) true)
              (Tree.split
                (Tree.witness (-192 / 83) true)
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-107 / 192) true)))))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 31) true)
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.witness (192 / 31) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.witness (64 / 11) true))
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.witness (-35 / 64) true))
                (Tree.witness (6) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.witness (-37 / 64) true))
                (Tree.witness (-55 / 96) true))))))))

private theorem cover5LLRRRRLLLLRRRRLLRLLLLRRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 16)⟩ : Box) 0 cover5LLRRRRLLLLRRRRLLRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 31) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-64 / 27) true)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (192 / 31) true))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (6) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (64 / 11) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 41) true)
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.witness (-96 / 41) true)))
              (Tree.split
                (Tree.witness (-64 / 27) true)
                (Tree.split
                  (Tree.witness (64 / 11) true)
                  (Tree.witness (-64 / 27) true))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (64 / 11) true)))

private theorem cover5LLRRRRLLLLRRRRLLRLLLLRRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) 0 cover5LLRRRRLLLLRRRRLLRLLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRLLLLRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLRRLR)

private def cover5LLRRRRLLLLRRRRLLRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 41) true)
                (Tree.witness (6) true))
              (Tree.witness (35 / 192) false)))
          (Tree.witness (17 / 96) false))
        (Tree.witness (-192 / 83) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.witness (192 / 31) true))
          (Tree.witness (17 / 96) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 27) true)
              (Tree.witness (17 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 41) true)
                (Tree.witness (6) true))
              (Tree.split
                (Tree.witness (-64 / 27) true)
                (Tree.witness (64 / 11) true))))
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.witness (17 / 96) false))))))
    (Tree.split
      (Tree.witness (35 / 192) false)
      (Tree.split
        (Tree.witness (1 / 6) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 12) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (-96 / 41) true))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.witness (-9 / 16) true)))
              (Tree.witness (1 / 6) false)))
          (Tree.witness (31 / 192) false)))))

private theorem cover5LLRRRRLLLLRRRRLLRLLLLRRRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 16)⟩ : Box) 0 cover5LLRRRRLLLLRRRRLLRLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRLLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.witness (64 / 11) true))
            (Tree.witness (35 / 192) false))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-12 / 5) true))
    (Tree.split
      (Tree.witness (6) true)
      (Tree.split
        (Tree.witness (64 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 27) true)
              (Tree.witness (64 / 11) true))
            (Tree.split
              (Tree.witness (-12 / 5) true)
              (Tree.witness (96 / 17) true)))
          (Tree.witness (96 / 17) true)))))

private theorem cover5LLRRRRLLLLRRRRLLRLLLLRRRRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 1 cover5LLRRRRLLLLRRRRLLRLLLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRLLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 4) true)
                (Tree.witness (-64 / 27) true))
              (Tree.witness (64 / 11) true))
            (Tree.witness (1 / 6) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 27) true)
            (Tree.split
              (Tree.witness (-96 / 41) true)
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.witness (-96 / 41) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.witness (-49 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (6) true)
        (Tree.split
          (Tree.witness (1 / 6) false)
          (Tree.witness (64 / 11) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.witness (-12 / 5) true))
              (Tree.witness (64 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 17) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 64) false)
                    (Tree.witness (96 / 17) true))
                  (Tree.witness (11 / 64) false)))
              (Tree.witness (96 / 17) true)))
          (Tree.witness (96 / 17) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.witness (-64 / 27) true))
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.witness (1 / 6) false))))
            (Tree.witness (31 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 4) true)
                (Tree.witness (-192 / 79) true))
              (Tree.witness (64 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 35) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 64) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (11 / 64) false)))
              (Tree.witness (192 / 35) true)))))))

private theorem cover5LLRRRRLLLLRRRRLLRLLLLRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 1 cover5LLRRRRLLLLRRRRLLRLLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRLLLLRRRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLRRRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLRRRRR)


private theorem cover5LLRRRRLLLLRRRRLLRLLLLRRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLRRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLRRRR)


private theorem cover5LLRRRRLLLLRRRRLLRLLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLRRR)


private theorem cover5LLRRRRLLLLRRRRLLRLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (5 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLRR)


private theorem cover5LLRRRRLLLLRRRRLLRLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLLR)

private def cover5LLRRRRLLLLRRRRLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 6) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (11 / 64) false)))
      (Tree.witness (1 / 6) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 7) true)
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.witness (-192 / 83) true)))
          (Tree.witness (31 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-96 / 41) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-96 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (31 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (31 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 27) true)
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (-64 / 27) true)))
          (Tree.witness (31 / 192) false)))))

private theorem cover5LLRRRRLLLLRRRRLLRLLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 cover5LLRRRRLLLLRRRRLLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.split
        (Tree.witness (6) true)
        (Tree.witness (1 / 6) false)))
    (Tree.witness (31 / 192) false))

private theorem cover5LLRRRRLLLLRRRRLLRLLLRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (5 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (5 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 cover5LLRRRRLLLLRRRRLLRLLLRRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRLLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 64) false)
        (Tree.split
          (Tree.witness (-13 / 24) true)
          (Tree.witness (1 / 6) false)))
      (Tree.split
        (Tree.witness (17 / 96) false)
        (Tree.witness (-55 / 96) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRLLLLRRRRLLRLLLRRRLL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 16)⟩ : Box) 0 cover5LLRRRRLLLLRRRRLLRLLLRRRLLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRLLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (6) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (6) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (6) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-9 / 16) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-64 / 27) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-107 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-53 / 96) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (11 / 64) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (1 / 6) false))
                (Tree.witness (-96 / 41) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 17) true)
                  (Tree.witness (1 / 6) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-107 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-12 / 5) true))))
            (Tree.witness (11 / 64) false))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (6) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (6) true)
            (Tree.witness (-13 / 24) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 11) true)
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.split
                    (Tree.witness (-55 / 96) true)
                    (Tree.witness (96 / 17) true))))
              (Tree.witness (64 / 11) true))
            (Tree.witness (11 / 64) false))
          (Tree.split
            (Tree.witness (64 / 11) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (64 / 11) true)))))))

private theorem cover5LLRRRRLLLLRRRRLLRLLLRRRLRL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) 1 cover5LLRRRRLLLLRRRRLLRLLLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRLLLLRRRRLLRLLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (31 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.witness (-107 / 192) true))
              (Tree.witness (-35 / 64) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (64 / 11) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-109 / 192) true)
          (Tree.witness (-5 / 16) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (31 / 192) false)))
              (Tree.witness (96 / 17) true))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRLLLLRRRRLLRLLLRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) 1 cover5LLRRRRLLLLRRRRLLRLLLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRLLLRRRLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-5 / 32), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLRRRLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLRRRLRR)


private theorem cover5LLRRRRLLLLRRRRLLRLLLRRRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (1 / 16), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLRRRLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLRRRLR)

private def cover5LLRRRRLLLLRRRRLLRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (17 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-49 / 192) true))
            (Tree.witness (1 / 6) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (64 / 11) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 17) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (-1638027 / 6250000) true))))
                  (Tree.witness (64 / 11) true))
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.split
                      (Tree.witness (96 / 17) true)
                      (Tree.witness (31 / 192) false))))))
            (Tree.witness (1 / 6) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRLLLLRRRRLLRLLLRRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) 4 cover5LLRRRRLLLLRRRRLLRLLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRLLLRRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (5 / 16), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (5 / 16), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLRRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLRRRR)


private theorem cover5LLRRRRLLLLRRRRLLRLLLRR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (5 / 16), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (5 / 16), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLRRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLRRR)


private theorem cover5LLRRRRLLLLRRRRLLRLLLR : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-9 / 16), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 = (⟨(-3 / 16), (-1 / 8), (-9 / 16), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLRL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLRR)


private theorem cover5LLRRRRLLLLRRRRLLRLLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 = (⟨(-1 / 4), (-3 / 16), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 = (⟨(-3 / 16), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLLR)

private def cover5LLRRRRLLLLRRRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRLLLLRRRRLLRLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) 0 cover5LLRRRRLLLLRRRRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRLL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLLR)

private def cover5LLRRRRLLLLRRRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.witness (-32 / 13) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (31 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.witness (96 / 17) true))
                (Tree.witness (31 / 192) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (11 / 64) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (11 / 64) false))
                    (Tree.witness (-12 / 5) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (17 / 96) false)
                        (Tree.witness (-23 / 96) true))
                      (Tree.witness (11 / 64) false))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-192 / 79) true)
                          (Tree.witness (11 / 64) false))
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-47 / 192) true)
                            (Tree.witness (96 / 17) true))
                          (Tree.split
                            (Tree.witness (-192 / 79) true)
                            (Tree.witness (192 / 35) true))))
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.split
                          (Tree.witness (-32 / 13) true)
                          (Tree.witness (11 / 64) false))))))
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.split
                    (Tree.witness (1 / 6) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (31 / 192) false)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-47 / 192) true)
                              (Tree.witness (-12 / 5) true))
                            (Tree.split
                              (Tree.witness (11 / 64) false)
                              (Tree.split
                                (Tree.witness (192 / 35) true)
                                (Tree.witness (1 / 6) false))))
                          (Tree.witness (31 / 192) false)))
                      (Tree.witness (31 / 192) false))))))
            (Tree.witness (1 / 6) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.witness (-49 / 192) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 4) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRLLLLRRRRLLRLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRLLLLRRRRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRLLLLRRRRLLRL : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRLLLLRRRRLLRLL) (hr.symm ▸ cover5LLRRRRLLLLRRRRLLRLR)

public theorem cover5LLRRRRLLLLRRRRLLRL_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-5 / 8), (-1 / 2), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := cover5LLRRRRLLLLRRRRLLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLRTree : Tree :=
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLR : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLR_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-97 / 256), (-3 / 8), (65 / 128), (33 / 64), (37 / 64), (75 / 128), (33 / 128), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRRRLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (67 / 128), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRLLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 38852541) false)
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRL : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRRLTree : Tree :=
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
          (Tree.split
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-50000000 / 38852541) false)))))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 149) false))))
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
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.witness (-192 / 149) false))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRRRTree : Tree :=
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
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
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
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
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
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (15679283 / 100000000) false)
                              (Tree.witness (-1638027 / 6250000) true))
                            (Tree.witness (15679283 / 100000000) false))
                          (Tree.witness (-50000000 / 38852541) false)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 149) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRRR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-45 / 256), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-45 / 256), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLR_checked : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-49 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRLLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLLTree : Tree :=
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
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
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
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (25000000 / 5300587) true))))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (29 / 192) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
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
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLLTree : Tree :=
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
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRLLTree : Tree :=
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
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (25000000 / 5300587) true)))))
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
                    (Tree.witness (-59 / 96) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (192 / 41) true)))))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-60607241 / 100000000) true)))))
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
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
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.witness (192 / 41) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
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
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-53 / 192) true)))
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
              (Tree.witness (-13 / 48) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (-39 / 64) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-39 / 64) true))))))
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
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-13 / 48) true)))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-39 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (75 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (75 / 128), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-53 / 192) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 192) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (29 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-59 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-59 / 96) true)))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) true)
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-11 / 32), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLLLR
private def cover5RLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (61 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (64 / 25) false))
                  (Tree.witness (-23 / 32) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 32) false)
                    (Tree.witness (12 / 5) false))
                  (Tree.witness (7 / 32) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-2 / 3) true)
                    (Tree.witness (64 / 25) false))
                  (Tree.witness (-35 / 48) true))
                (Tree.witness (23 / 96) false))
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (48 / 19) false))
                  (Tree.witness (-23 / 32) true))))))
        (Tree.witness (5 / 24) false))
      (Tree.witness (15 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (32 / 13) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-45 / 64) true)))
        (Tree.witness (-17 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (96 / 43) false))
                  (Tree.witness (13 / 64) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 6) false)
                        (Tree.witness (192 / 25) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (1 / 6) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (48 / 5) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (48 / 5) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 83) false))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-65 / 96) true))))
        (Tree.witness (13 / 64) false))))

private theorem cover5RLLRLL : Exterior false true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover5RLLRLLTree (by decide +kernel)

private def cover5RLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (49 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 35) false)
                (Tree.witness (-47 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 24) false)
                  (Tree.witness (192 / 73) false))
                (Tree.witness (13 / 64) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.witness (-73 / 96) true))
              (Tree.split
                (Tree.witness (8 / 3) false)
                (Tree.witness (-23 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 71) false)
              (Tree.split
                (Tree.witness (64 / 23) false)
                (Tree.witness (11 / 48) false)))
            (Tree.witness (192 / 77) false))))
      (Tree.witness (5 / 24) false))
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 24) false)
        (Tree.split
          (Tree.witness (19 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (37 / 192) false)
                  (Tree.witness (96 / 37) false))
                (Tree.witness (35 / 192) false))
              (Tree.witness (1 / 6) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 37) false)
                (Tree.witness (11 / 64) false))
              (Tree.witness (31 / 192) false)))))
      (Tree.witness (35 / 192) false)))

private theorem cover5RLLRLRL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover5RLLRLRLTree (by decide +kernel)

private def cover5RLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-17 / 24) true)
          (Tree.split
            (Tree.witness (48 / 19) false)
            (Tree.witness (-71 / 96) true))))
      (Tree.witness (-139 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (43 / 192) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 77) false))
                (Tree.witness (-23 / 32) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (96 / 49) false))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 25) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 79) false)))
              (Tree.witness (31 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 27) false)
                (Tree.witness (-3 / 4) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 85) false))
                (Tree.witness (-139 / 192) true))))))
      (Tree.split
        (Tree.witness (13 / 64) false)
        (Tree.witness (-137 / 192) true))))

private theorem cover5RLLRLRR : Exterior false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover5RLLRLRRTree (by decide +kernel)


private theorem cover5RLLRLR : Exterior false true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5RLLRLRL) (hr.symm ▸ cover5RLLRLRR)


private theorem cover5RLLRL : Exterior false true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover5RLLRLL) (hr.symm ▸ cover5RLLRLR)

private def cover5RLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 32) false)
          (Tree.witness (192 / 89) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 41) false)
              (Tree.witness (65 / 192) false))
            (Tree.split
              (Tree.witness (16 / 7) false)
              (Tree.witness (5 / 16) false)))
          (Tree.witness (64 / 29) false)))
      (Tree.split
        (Tree.witness (77 / 192) false)
        (Tree.split
          (Tree.witness (37 / 96) false)
          (Tree.witness (2) false))))
    (Tree.split
      (Tree.witness (61 / 192) false)
      (Tree.witness (31 / 96) false)))

private theorem cover5RLLRRLLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover5RLLRRLLLTree (by decide +kernel)

private def cover5RLLRRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 91) false)
        (Tree.witness (32 / 15) false))
      (Tree.witness (32 / 15) false))
    (Tree.witness (55 / 192) false))

private theorem cover5RLLRRLLRLLLLL : Exterior false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover5RLLRRLLRLLLLLTree (by decide +kernel)

private def cover5RLLRRLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (24 / 11) false))
            (Tree.witness (47 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-47 / 192) true))
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (-7 / 32) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 43) false)
            (Tree.witness (23 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (48 / 23) false))
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.split
                (Tree.witness (-11 / 48) true)
                (Tree.witness (35 / 192) false))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.witness (64 / 29) false))
            (Tree.witness (13 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 23) false)
                    (Tree.witness (-23 / 96) true))
                  (Tree.split
                    (Tree.witness (192 / 89) false)
                    (Tree.witness (17 / 96) false)))
                (Tree.witness (3 / 16) false)))
            (Tree.witness (17 / 96) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 43) false)
            (Tree.witness (37 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (48 / 23) false))
            (Tree.witness (1 / 6) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-11 / 48) true)
        (Tree.witness (192 / 95) false))
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 23) false)
          (Tree.split
            (Tree.witness (-47 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 95) false)
                    (Tree.witness (-11 / 48) true))
                  (Tree.witness (96 / 49) false)))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (192 / 95) false))))

private theorem cover5RLLRRLLRLLLLRL : Exterior false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) 4 cover5RLLRRLLRLLLLRLTree (by decide +kernel)

private def cover5RLLRRLLRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (13 / 64) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 32) true)
        (Tree.split
          (Tree.witness (59 / 192) false)
          (Tree.witness (-15 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (49 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.witness (-23 / 96) true))
            (Tree.witness (13 / 64) false)))
        (Tree.split
          (Tree.witness (13 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.witness (96 / 49) false))
            (Tree.witness (37 / 192) false))))))

private theorem cover5RLLRRLLRLLLLRR : Exterior false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) 4 cover5RLLRRLLRLLLLRRTree (by decide +kernel)


private theorem cover5RLLRRLLRLLLLR : Exterior false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 4), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5RLLRRLLRLLLLRL) (hr.symm ▸ cover5RLLRRLLRLLLLRR)


private theorem cover5RLLRRLLRLLLL : Exterior false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5RLLRRLLRLLLLL) (hr.symm ▸ cover5RLLRRLLRLLLLR)

private def cover5RLLRRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 29) false)
      (Tree.split
        (Tree.witness (25 / 96) false)
        (Tree.witness (48 / 23) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 89) false)
              (Tree.split
                (Tree.witness (48 / 23) false)
                (Tree.witness (13 / 64) false)))
            (Tree.witness (96 / 47) false))
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 11) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (96 / 47) false)))
        (Tree.witness (48 / 23) false))
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 95) false)
              (Tree.split
                (Tree.witness (2) false)
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.witness (-49 / 192) true))))
            (Tree.witness (192 / 97) false))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 95) false)
              (Tree.split
                (Tree.witness (2) false)
                (Tree.witness (35 / 192) false)))
            (Tree.witness (192 / 97) false))))))

private theorem cover5RLLRRLLRLLLR : Exterior false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5RLLRRLLRLLLRTree (by decide +kernel)


private theorem cover5RLLRRLLRLLL : Exterior false true false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5RLLRRLLRLLLL) (hr.symm ▸ cover5RLLRRLLRLLLR)

private def cover5RLLRRLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (24 / 11) false)
      (Tree.witness (7 / 24) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 11) false)
                (Tree.witness (35 / 192) false))
              (Tree.witness (31 / 192) false))
            (Tree.witness (37 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 7) false)
                (Tree.witness (1 / 6) false))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (31 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 23) false)
              (Tree.split
                (Tree.witness (64 / 31) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 47) false)
                        (Tree.split
                          (Tree.witness (192 / 97) false)
                          (Tree.witness (17 / 96) false)))
                      (Tree.witness (2) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (48 / 23) false)
                        (Tree.split
                          (Tree.witness (96 / 47) false)
                          (Tree.witness (31 / 192) false)))
                      (Tree.witness (13 / 64) false)))
                  (Tree.witness (192 / 97) false))))
            (Tree.witness (64 / 31) false))
          (Tree.witness (192 / 95) false)))
      (Tree.split
        (Tree.witness (1 / 6) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (47 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (47 / 192) false)
                        (Tree.split
                          (Tree.witness (192 / 101) false)
                          (Tree.witness (37 / 192) false)))
                      (Tree.witness (192 / 101) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15 / 64) false)
                        (Tree.split
                          (Tree.witness (64 / 33) false)
                          (Tree.witness (35 / 192) false)))
                      (Tree.witness (64 / 33) false))))
                (Tree.witness (35 / 192) false)))
            (Tree.split
              (Tree.witness (23 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 97) false))
                (Tree.witness (1 / 6) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 31) false)
                (Tree.witness (37 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 17) false))
                (Tree.witness (1 / 6) false)))
            (Tree.split
              (Tree.witness (2) false)
              (Tree.split
                (Tree.witness (192 / 97) false)
                (Tree.witness (15679283 / 100000000) false))))))))

private theorem cover5RLLRRLLRLLRL : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5RLLRRLLRLLRLTree (by decide +kernel)

private def cover5RLLRRLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 85) false)
      (Tree.split
        (Tree.witness (19 / 96) false)
        (Tree.witness (192 / 91) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 6) false)
        (Tree.witness (192 / 91) false))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 47) false)
              (Tree.split
                (Tree.witness (192 / 95) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (2) false))
          (Tree.witness (64 / 33) false)))))

private theorem cover5RLLRRLLRLLRR : Exterior false true false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover5RLLRRLLRLLRRTree (by decide +kernel)


private theorem cover5RLLRRLLRLLR : Exterior false true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5RLLRRLLRLLRL) (hr.symm ▸ cover5RLLRRLLRLLRR)


private theorem cover5RLLRRLLRLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5RLLRRLLRLLL) (hr.symm ▸ cover5RLLRRLLRLLR)

private def cover5RLLRRLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (25 / 64) false)
        (Tree.split
          (Tree.witness (32 / 17) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 96) true)
              (Tree.split
                (Tree.witness (23 / 64) false)
                (Tree.witness (32 / 17) false)))
            (Tree.witness (65 / 192) false))))
      (Tree.witness (192 / 101) false))
    (Tree.split
      (Tree.split
        (Tree.witness (48 / 25) false)
        (Tree.split
          (Tree.witness (192 / 101) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (19 / 64) false)
                  (Tree.split
                    (Tree.witness (32 / 17) false)
                    (Tree.witness (25 / 96) false)))
                (Tree.witness (32 / 17) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (65 / 192) false)
                  (Tree.split
                    (Tree.witness (48 / 25) false)
                    (Tree.witness (7 / 24) false)))
                (Tree.witness (48 / 25) false)))
            (Tree.witness (192 / 107) false))))
      (Tree.witness (192 / 101) false)))

private theorem cover5RLLRRLLRLR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover5RLLRRLLRLRTree (by decide +kernel)


private theorem cover5RLLRRLLRL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLLRRLLRLL) (hr.symm ▸ cover5RLLRRLLRLR)

private def cover5RLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (47 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 64) false)
        (Tree.split
          (Tree.witness (9 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16 / 9) false)
                (Tree.witness (25 / 96) false))
              (Tree.witness (61 / 192) false))
            (Tree.witness (11 / 48) false))))
      (Tree.split
        (Tree.witness (49 / 192) false)
        (Tree.split
          (Tree.witness (53 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (43 / 192) false)
              (Tree.witness (96 / 53) false))
            (Tree.witness (37 / 192) false))))))

private theorem cover5RLLRRLLRR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover5RLLRRLLRRTree (by decide +kernel)


private theorem cover5RLLRRLLR : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLLRRLLRL) (hr.symm ▸ cover5RLLRRLLRR)


private theorem cover5RLLRRLL : Exterior false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLLRRLLL) (hr.symm ▸ cover5RLLRRLLR)

private def cover5RLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (96 / 47) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-161 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.witness (192 / 91) false))
              (Tree.witness (-161 / 192) true)))
          (Tree.witness (-163 / 192) true))
        (Tree.witness (-163 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (71 / 192) false)
              (Tree.split
                (Tree.witness (-173 / 192) true)
                (Tree.witness (21 / 64) false)))
            (Tree.witness (67 / 192) false))
          (Tree.witness (32 / 17) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-85 / 96) true)
            (Tree.witness (32 / 17) false))
          (Tree.witness (-89 / 96) true)))))

private theorem cover5RLLRRLRL : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover5RLLRRLRLTree (by decide +kernel)

private def cover5RLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 15) false)
            (Tree.split
              (Tree.witness (192 / 91) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (43 / 192) false)
                    (Tree.split
                      (Tree.witness (48 / 23) false)
                      (Tree.split
                        (Tree.witness (48 / 7) true)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (37 / 192) false))
                (Tree.witness (192 / 95) false))))
          (Tree.witness (48 / 25) false))
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 11) false)
            (Tree.split
              (Tree.witness (192 / 89) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (64 / 31) false))))
          (Tree.witness (96 / 49) false)))
      (Tree.witness (64 / 33) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 24) false)
                (Tree.witness (96 / 47) false))
              (Tree.witness (11 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (24 / 13) false)
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.witness (48 / 25) false))))
              (Tree.witness (31 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 25) false)
              (Tree.witness (-161 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.witness (-25 / 32) true))
                  (Tree.witness (-149 / 192) true))
                (Tree.witness (64 / 33) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 107) false)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-51 / 64) true)
                (Tree.witness (64 / 31) false))
              (Tree.witness (-161 / 192) true))
            (Tree.witness (1 / 6) false))
          (Tree.split
            (Tree.witness (-163 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (96 / 49) false))
              (Tree.witness (-5 / 6) true)))))
      (Tree.split
        (Tree.witness (192 / 107) false)
        (Tree.witness (96 / 53) false))))

private theorem cover5RLLRRLRR : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover5RLLRRLRRTree (by decide +kernel)


private theorem cover5RLLRRLR : Exterior false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLLRRLRL) (hr.symm ▸ cover5RLLRRLRR)


private theorem cover5RLLRRL : Exterior false true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLLRRLL) (hr.symm ▸ cover5RLLRRLR)

private def cover5RLLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (64 / 29) false)
      (Tree.witness (57 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (61 / 192) false)
          (Tree.witness (-161 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 64) true)
            (Tree.split
              (Tree.witness (24 / 11) false)
              (Tree.witness (-83 / 96) true)))
          (Tree.witness (-161 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 96) false)
          (Tree.split
            (Tree.witness (-7 / 8) true)
            (Tree.split
              (Tree.witness (85 / 96) true)
              (Tree.witness (-181 / 192) true))))
        (Tree.witness (29 / 32) true))))

private theorem cover5RLLRRRLL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover5RLLRRRLLTree (by decide +kernel)

private def cover5RLLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 85) false)
            (Tree.split
              (Tree.witness (11 / 48) false)
              (Tree.witness (192 / 91) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 85) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (192 / 89) false))
              (Tree.witness (48 / 23) false))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (2) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (192 / 95) false))
                      (Tree.witness (1 / 6) false)))
                  (Tree.split
                    (Tree.witness (48 / 23) false)
                    (Tree.split
                      (Tree.witness (64 / 31) false)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 23) false)
                    (Tree.split
                      (Tree.witness (48 / 23) false)
                      (Tree.witness (3 / 16) false)))
                  (Tree.witness (96 / 47) false))))))
        (Tree.split
          (Tree.witness (24 / 11) false)
          (Tree.split
            (Tree.witness (24 / 11) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (96 / 47) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 43) false)
          (Tree.split
            (Tree.witness (64 / 29) false)
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.witness (64 / 31) false))))
        (Tree.witness (32 / 15) false)))
    (Tree.witness (192 / 103) false))

private theorem cover5RLLRRRLRL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover5RLLRRRLRLTree (by decide +kernel)

private def cover5RLLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (96 / 47) false))
            (Tree.witness (31 / 192) false))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 16) false)
              (Tree.witness (64 / 31) false))
            (Tree.witness (19 / 96) false))
          (Tree.witness (7 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.witness (24 / 11) false)
            (Tree.witness (35 / 192) false))
          (Tree.witness (3 / 16) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (9 / 32) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (47 / 192) false)
                    (Tree.split
                      (Tree.witness (32 / 17) false)
                      (Tree.witness (3 / 16) false)))
                  (Tree.witness (192 / 103) false)))
              (Tree.split
                (Tree.witness (13 / 48) false)
                (Tree.witness (16 / 9) false)))
            (Tree.witness (41 / 192) false)))
        (Tree.split
          (Tree.witness (24 / 13) false)
          (Tree.split
            (Tree.witness (24 / 13) false)
            (Tree.witness (41 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (167 / 192) true)
            (Tree.witness (17 / 64) false))
          (Tree.split
            (Tree.witness (24 / 13) false)
            (Tree.split
              (Tree.witness (5 / 24) false)
              (Tree.split
                (Tree.witness (11 / 48) false)
                (Tree.witness (16 / 9) false)))))
        (Tree.witness (24 / 13) false))))

private theorem cover5RLLRRRLRR : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover5RLLRRRLRRTree (by decide +kernel)


private theorem cover5RLLRRRLR : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLLRRRLRL) (hr.symm ▸ cover5RLLRRRLRR)


private theorem cover5RLLRRRL : Exterior false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLLRRRLL) (hr.symm ▸ cover5RLLRRRLR)

private def cover5RLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 89) false)
      (Tree.split
        (Tree.witness (-167 / 192) true)
        (Tree.witness (24 / 13) false)))
    (Tree.split
      (Tree.witness (192 / 95) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 31) false)
                (Tree.witness (-83 / 96) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-13 / 16) true))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 31) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (48 / 23) false))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.split
                (Tree.witness (192 / 95) false)
                (Tree.witness (-55 / 64) true)))))
        (Tree.witness (192 / 103) false))))

private theorem cover5RLLRRRR : Exterior false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover5RLLRRRRTree (by decide +kernel)


private theorem cover5RLLRRR : Exterior false true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover5RLLRRRL) (hr.symm ▸ cover5RLLRRRR)


private theorem cover5RLLRR : Exterior false true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover5RLLRRL) (hr.symm ▸ cover5RLLRRR)


private theorem cover5RLLR : Exterior false true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLLRL) (hr.symm ▸ cover5RLLRR)

public theorem cover5RLLR_checked : Exterior false true false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover5RLLR

end CFM.Six.PhaseCover
