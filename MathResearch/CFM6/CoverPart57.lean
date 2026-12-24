module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RRLLLLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-173 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-27 / 64) true)
                    (Tree.split
                      (Tree.witness (192 / 145) false)
                      (Tree.split
                        (Tree.witness (192 / 145) false)
                        (Tree.split
                          (Tree.witness (-169 / 192) true)
                          (Tree.witness (-79 / 192) true)))))
                  (Tree.split
                    (Tree.witness (0) false)
                    (Tree.split
                      (Tree.witness (1 / 96) false)
                      (Tree.witness (-41 / 48) true)))))
              (Tree.witness (-1 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 8) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-27 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-55 / 64) true)
                          (Tree.witness (-47 / 96) true))
                        (Tree.split
                          (Tree.witness (-83 / 96) true)
                          (Tree.witness (-89 / 192) true))))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-85 / 96) true)
                          (Tree.witness (4 / 3) false))
                        (Tree.split
                          (Tree.witness (-173 / 192) true)
                          (Tree.split
                            (Tree.witness (-83 / 192) true)
                            (Tree.witness (-167 / 192) true))))
                      (Tree.witness (-83 / 96) true)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 96) false)
                      (Tree.witness (-27 / 32) true))
                    (Tree.witness (-169 / 192) true))))
              (Tree.witness (1 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-89 / 96) true)
                (Tree.split
                  (Tree.witness (192 / 145) false)
                  (Tree.witness (-173 / 192) true)))
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 96) false)
                    (Tree.witness (-91 / 96) true))
                  (Tree.witness (-181 / 192) true))))
            (Tree.witness (-57 / 64) true)))
        (Tree.split
          (Tree.witness (-1 / 64) false)
          (Tree.witness (-179 / 192) true))))
    (Tree.witness (-1 / 48) false))

private theorem cover2RRLLLLLLRLRLL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLRLRLLTree (by decide +kernel)

private def cover2RRLLLLLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-179 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-161 / 192) true)
                        (Tree.split
                          (Tree.witness (-57 / 64) true)
                          (Tree.witness (-15 / 32) true)))
                      (Tree.witness (-167 / 192) true))
                    (Tree.witness (-85 / 96) true))
                  (Tree.witness (-7 / 8) true)))
              (Tree.split
                (Tree.witness (-59 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 96) false)
                      (Tree.witness (-85 / 96) true))
                    (Tree.witness (-175 / 192) true))
                  (Tree.witness (-43 / 48) true))))
            (Tree.witness (-57 / 64) true))
          (Tree.witness (-59 / 64) true))
        (Tree.witness (-173 / 192) true)))
    (Tree.split
      (Tree.witness (-185 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 96) false)
          (Tree.witness (-31 / 32) true))
        (Tree.witness (-1 / 24) false))))

private theorem cover2RRLLLLLLRLRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 3 cover2RRLLLLLLRLRLRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLRL : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover2RRLLLLLLRLRLL) (hr.symm ▸ cover2RRLLLLLLRLRLR)

private def cover2RRLLLLLLRLRRTree : Tree :=
  (Tree.witness (-181 / 192) true)

private theorem cover2RRLLLLLLRLRR : Exterior true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true false true (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 2 cover2RRLLLLLLRLRRTree (by decide +kernel)


private theorem cover2RRLLLLLLRLR : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover2RRLLLLLLRLRL) (hr.symm ▸ cover2RRLLLLLLRLRR)

public theorem cover2RRLLLLLLRLR_checked : Exterior true false true (⟨(1 / 4), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (-1), (-1 / 2)⟩ : Box) := cover2RRLLLLLLRLR
private def cover5LLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (41 / 192) false)
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.witness (41 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (7 / 32) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (13 / 64) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRLRRLRL : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 cover5LLRRLRRLRLTree (by decide +kernel)

private def cover5LLRRLRRLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (37 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (35 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (37 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (3 / 16) false)
                          (Tree.split
                            (Tree.witness (96 / 53) false)
                            (Tree.witness (37 / 192) false)))
                        (Tree.witness (35 / 192) false)))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (96 / 13) true)
                        (Tree.witness (35 / 192) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (19 / 96) false)
                          (Tree.witness (48 / 7) true))
                        (Tree.witness (3 / 16) false))))
                  (Tree.witness (3 / 16) false)))
              (Tree.witness (11 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 13) true)
              (Tree.witness (35 / 192) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (37 / 192) false)
                    (Tree.split
                      (Tree.witness (19 / 96) false)
                      (Tree.split
                        (Tree.witness (8) true)
                        (Tree.witness (3 / 16) false))))
                  (Tree.witness (35 / 192) false))
                (Tree.witness (32 / 5) true))
              (Tree.split
                (Tree.witness (11 / 64) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.split
                      (Tree.witness (35 / 192) false)
                      (Tree.split
                        (Tree.witness (64 / 9) true)
                        (Tree.witness (11 / 64) false))))
                  (Tree.witness (1 / 6) false))))))
        (Tree.witness (35 / 192) false)))
    (Tree.witness (1 / 6) false))

private theorem cover5LLRRLRRLRRLLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 cover5LLRRLRRLRRLLLTree (by decide +kernel)

private def cover5LLRRLRRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (37 / 192) false)
        (Tree.witness (-192 / 173) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 64) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (3 / 16) false))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (3 / 16) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRLRRLRRLLRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRLRRLRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 27) false)
        (Tree.split
          (Tree.witness (-16 / 13) false)
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-48 / 41) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (3 / 16) false)
                        (Tree.witness (-192 / 163) false))
                      (Tree.witness (32 / 5) true))
                    (Tree.witness (35 / 192) false)))
                (Tree.witness (11 / 64) false))
              (Tree.witness (-192 / 163) false)))))
      (Tree.split
        (Tree.witness (11 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (1 / 6) false))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRLRRLRRLLRLRLL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRRLRRLLRLRLLTree (by decide +kernel)

private def cover5LLRRLRRLRRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 163) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 27) false)
                  (Tree.witness (96 / 13) true))
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (3 / 16) false)
                      (Tree.witness (64 / 9) true))
                    (Tree.witness (3 / 16) false))))
              (Tree.witness (-96 / 83) false)))
          (Tree.split
            (Tree.witness (13 / 64) false)
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.split
                  (Tree.witness (-96 / 79) false)
                  (Tree.witness (192 / 31) true)))
              (Tree.witness (-192 / 163) false))
            (Tree.split
              (Tree.witness (48 / 7) true)
              (Tree.witness (-64 / 53) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.witness (3 / 16) false))
              (Tree.witness (-6 / 5) false))
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.split
                (Tree.witness (32 / 5) true)
                (Tree.split
                  (Tree.witness (-6 / 5) false)
                  (Tree.witness (192 / 31) true)))))))
      (Tree.split
        (Tree.witness (37 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 16) false)
                  (Tree.witness (32 / 5) true))
                (Tree.witness (17 / 96) false))
              (Tree.witness (-16 / 13) false)))
          (Tree.split
            (Tree.witness (11 / 64) false)
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 64) false)
                  (Tree.split
                    (Tree.witness (-16 / 13) false)
                    (Tree.witness (11 / 64) false)))
                (Tree.witness (1 / 6) false)))))))
    (Tree.witness (-6 / 5) false))

private theorem cover5LLRRLRRLRRLLRLRLR : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 2 cover5LLRRLRRLRRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRLRRLRRLLRLRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-3 / 8), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRRLRRLLRLRLL) (hr.symm ▸ cover5LLRRLRRLRRLLRLRLR)

private def cover5LLRRLRRLRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (35 / 192) false)
      (Tree.witness (-96 / 79) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (35 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 96) false)
                    (Tree.split
                      (Tree.witness (-64 / 53) false)
                      (Tree.witness (17 / 96) false)))
                  (Tree.witness (1 / 6) false)))
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (192 / 29) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (64 / 11) true)))))
            (Tree.witness (17 / 96) false)))
        (Tree.witness (31 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-6 / 5) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRLRRLRRLLRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRRLRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRLRRLRRLLRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRRLRRLLRLRL) (hr.symm ▸ cover5LLRRLRRLRRLLRLRR)


private theorem cover5LLRRLRRLRRLLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRRLRRLLRLL) (hr.symm ▸ cover5LLRRLRRLRRLLRLR)

private def cover5LLRRLRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (35 / 192) false)
    (Tree.split
      (Tree.split
        (Tree.witness (17 / 96) false)
        (Tree.split
          (Tree.witness (11 / 64) false)
          (Tree.split
            (Tree.witness (-192 / 157) false)
            (Tree.witness (31 / 192) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRLRRLRRLLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) 4 cover5LLRRLRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRLRRLRRLLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRRLRRLLRL) (hr.symm ▸ cover5LLRRLRRLRRLLRR)


private theorem cover5LLRRLRRLRRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRRLRRLLL) (hr.symm ▸ cover5LLRRLRRLRRLLR)

private def cover5LLRRLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (5 / 24) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 24) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (37 / 192) false)))
          (Tree.split
            (Tree.witness (192 / 125) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-2 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (8) true)
            (Tree.split
              (Tree.witness (192 / 25) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 192) false)
                    (Tree.witness (96 / 13) true))
                  (Tree.witness (17 / 96) false))
                (Tree.witness (64 / 9) true))))
          (Tree.witness (192 / 23) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 11) true)
              (Tree.witness (11 / 64) false))
            (Tree.split
              (Tree.witness (32 / 5) true)
              (Tree.witness (17 / 96) false)))
          (Tree.witness (96 / 13) true))))
    (Tree.split
      (Tree.witness (37 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 6) false)
                (Tree.split
                  (Tree.witness (8 / 5) false)
                  (Tree.witness (31 / 192) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (192 / 131) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (17 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.witness (48 / 7) true))
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRLRRLRRLRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 cover5LLRRLRRLRRLRLTree (by decide +kernel)

private def cover5LLRRLRRLRRLRRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRLRRLRRLRRLL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRRLRRLRRLLTree (by decide +kernel)

private def cover5LLRRLRRLRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-41 / 64) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (48 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 96) false)
                (Tree.split
                  (Tree.witness (-64 / 53) false)
                  (Tree.witness (3 / 16) false)))
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (35 / 192) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 31) true)
                (Tree.split
                  (Tree.witness (6) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 155) false)
                      (Tree.witness (3 / 16) false))
                    (Tree.witness (64 / 11) true))))
              (Tree.witness (192 / 29) true))
            (Tree.split
              (Tree.split
                (Tree.witness (6) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (32 / 5) true))
                  (Tree.split
                    (Tree.witness (11 / 64) false)
                    (Tree.split
                      (Tree.witness (64 / 11) true)
                      (Tree.witness (1 / 6) false)))))
              (Tree.witness (32 / 5) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-192 / 157) false)
            (Tree.witness (-121 / 192) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-96 / 77) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-2 / 3) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (8) true)
        (Tree.split
          (Tree.witness (-2 / 3) true)
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 29) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (-131 / 192) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRLRRLRRLRRLRL : Exterior false true false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRRLRRLRRLRLTree (by decide +kernel)

private def cover5LLRRLRRLRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (64 / 11) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (6) true))
            (Tree.witness (-43 / 64) true))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-65 / 96) true))

private theorem cover5LLRRLRRLRRLRRLRR : Exterior false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 1 cover5LLRRLRRLRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRLRRLRRLRRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-3 / 8), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 0 = (⟨(-3 / 8), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRRLRRLRRLRL) (hr.symm ▸ cover5LLRRLRRLRRLRRLRR)


private theorem cover5LLRRLRRLRRLRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRRLRRLRRLL) (hr.symm ▸ cover5LLRRLRRLRRLRRLR)

private def cover5LLRRLRRLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (3 / 16) false)
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-65 / 96) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRLRRLRRLRRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4)⟩ : Box) 0 cover5LLRRLRRLRRLRRRLTree (by decide +kernel)

private def cover5LLRRLRRLRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 16) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (17 / 96) false)
                      (Tree.split
                        (Tree.witness (96 / 59) false)
                        (Tree.witness (17 / 96) false)))
                    (Tree.witness (1 / 6) false)))
                (Tree.witness (64 / 43) false))
              (Tree.split
                (Tree.witness (31 / 192) false)
                (Tree.split
                  (Tree.witness (1 / 6) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-43 / 64) true)
                      (Tree.witness (192 / 31) true))
                    (Tree.witness (31 / 192) false))))))
          (Tree.witness (1 / 6) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-6 / 5) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-24 / 19) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-96 / 77) false)
                        (Tree.witness (-43 / 64) true))
                      (Tree.witness (96 / 65) false)))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-127 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.witness (-65 / 96) true))
                        (Tree.witness (-131 / 192) true))))
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.split
            (Tree.witness (35 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (192 / 139) false)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (17 / 96) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 139) false)
            (Tree.witness (6) true))
          (Tree.witness (192 / 137) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (24 / 17) false)
              (Tree.witness (-133 / 192) true)))
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.witness (24 / 17) false)
              (Tree.witness (-11 / 16) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-127 / 192) true)
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.witness (-131 / 192) true)))

private theorem cover5LLRRLRRLRRLRRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0)⟩ : Box) 0 cover5LLRRLRRLRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRLRRLRRLRRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (-1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) 4 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 4), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRRLRRLRRRL) (hr.symm ▸ cover5LLRRLRRLRRLRRRR)


private theorem cover5LLRRLRRLRRLRR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (3 / 4), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 3 (hl.symm ▸ cover5LLRRLRRLRRLRRL) (hr.symm ▸ cover5LLRRLRRLRRLRRR)


private theorem cover5LLRRLRRLRRLR : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 (hl.symm ▸ cover5LLRRLRRLRRLRL) (hr.symm ▸ cover5LLRRLRRLRRLRR)


private theorem cover5LLRRLRRLRRL : Exterior false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover5LLRRLRRLRRLL) (hr.symm ▸ cover5LLRRLRRLRRLR)

private def cover5LLRRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 6) false)
              (Tree.witness (-17 / 24) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (31 / 192) false))
      (Tree.witness (-11 / 16) true)))

private theorem cover5LLRRLRRLRRR : Exterior false true false (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 cover5LLRRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRLRRLRR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover5LLRRLRRLRRL) (hr.symm ▸ cover5LLRRLRRLRRR)


private theorem cover5LLRRLRRLR : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5LLRRLRRLRL) (hr.symm ▸ cover5LLRRLRRLRR)

public theorem cover5LLRRLRRLR_checked : Exterior false true false (⟨(-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1), (-1), (0)⟩ : Box) := cover5LLRRLRRLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 cover5LLRRRRRRRLRLLLLLLLLRRRLRRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRR
private def cover5LLRRRRRRRLRLLLRLLLLLRLTree : Tree :=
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
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRL : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRL_checked : Exterior false true false (⟨(-3 / 16), (-1 / 8), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))))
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (-115 / 192) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-7 / 24) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-7 / 24) true)))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-59 / 192) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLLLTree : Tree :=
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
                  (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-53 / 192) true)))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 48) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-53 / 192) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-9 / 32) true)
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
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-29 / 48) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 48) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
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
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-9 / 32) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))))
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
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-61 / 192) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-59 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-5 / 16) true)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLLLRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLLLR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLLLR
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-50000000 / 38852541) false))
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
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (25000000 / 5300587) true))))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-192 / 149) false)))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (25000000 / 5300587) true))))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLRLTree : Tree :=
  (Tree.split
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
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (-48 / 37) false))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (15679283 / 100000000) false))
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
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-48 / 37) false))
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.witness (-48 / 37) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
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
                (Tree.witness (-48 / 37) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false)))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLRRTree : Tree :=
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
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (35 / 128), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (77 / 128), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (77 / 128), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLRTree : Tree :=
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-48 / 37) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (67 / 128), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (67 / 128), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLRTree : Tree :=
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
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-192 / 149) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-47 / 128), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-47 / 128), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRL_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-3 / 8), (-23 / 64), (33 / 64), (17 / 32), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (32 / 7) true))))
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (-96 / 73) false))))))
      (Tree.witness (-48 / 37) false))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (32 / 7) true)))
      (Tree.witness (-64 / 49) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (32 / 7) true))))
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 192) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.witness (192 / 43) true)))))
          (Tree.witness (-64 / 49) false))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-119 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-55 / 192) true))
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.witness (-55 / 192) true)))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-19 / 64) true))))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (32 / 7) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-64 / 49) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.witness (-9 / 32) true)))
                  (Tree.witness (-64 / 49) false)))))
          (Tree.witness (-96 / 73) false))
        (Tree.witness (-48 / 37) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.witness (-5 / 8) true))
                (Tree.witness (-5 / 8) true)))))
        (Tree.witness (-5 / 8) true)))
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
                      (Tree.witness (-121 / 192) true)
                      (Tree.witness (-55 / 192) true))
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-96 / 73) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-53 / 192) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-5 / 8) true)))
          (Tree.split
            (Tree.witness (-61 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.witness (-96 / 73) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-53 / 192) true))
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-53 / 192) true)))
                  (Tree.witness (-121 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-55 / 192) true))
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.witness (-121 / 192) true))
                (Tree.witness (-121 / 192) true)))))
        (Tree.witness (-121 / 192) true))
      (Tree.witness (-121 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-53 / 192) true)
      (Tree.split
        (Tree.witness (192 / 43) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.witness (-9 / 32) true))
          (Tree.split
            (Tree.witness (-96 / 73) false)
            (Tree.witness (-9 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-121 / 192) true)))
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-121 / 192) true)))
            (Tree.witness (-19 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-5 / 8) true)))
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.split
                    (Tree.witness (192 / 43) true)
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.witness (-55 / 192) true))))
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-55 / 192) true))))
                (Tree.witness (192 / 43) true)))
            (Tree.witness (-55 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-121 / 192) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-5 / 8) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.witness (-192 / 145) false))
                  (Tree.witness (-61 / 96) true))
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (192 / 43) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (5 / 16), (21 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (21 / 64), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (41 / 64), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (41 / 64), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-96 / 73) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-7 / 24) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (-5 / 8) true)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-55 / 192) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-119 / 192) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.witness (-121 / 192) true))))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (37 / 64), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (37 / 64), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (192 / 43) true)))
    (Tree.split
      (Tree.witness (-5 / 8) true)
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-96 / 73) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-21 / 64), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-11 / 64), (-5 / 32), (-21 / 64), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 = (⟨(-11 / 64), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.witness (32 / 7) true))
    (Tree.split
      (Tree.witness (-55 / 192) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-19 / 64) true))
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-7 / 24) true))))
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-19 / 64) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLR : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLL : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLL_checked : Exterior false true false (⟨(-3 / 16), (-5 / 32), (-11 / 32), (-5 / 16), (9 / 16), (19 / 32), (5 / 8), (21 / 32), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLRLRLRLL
private def cover6RLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.witness (37 / 192) false)
              (Tree.witness (-31 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (53 / 192) false)
            (Tree.witness (-71 / 192) true))
          (Tree.split
            (Tree.witness (17 / 64) false)
            (Tree.split
              (Tree.witness (13 / 64) false)
              (Tree.witness (-73 / 192) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.witness (3 / 16) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.split
            (Tree.witness (192) false)
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.witness (96) false))))
        (Tree.witness (-77 / 192) true))
      (Tree.witness (-11 / 32) true)))

private theorem cover6RLRLLLL : Exterior false false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover6RLRLLLLTree (by decide +kernel)

private def cover6RLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.witness (-29 / 96) true))
          (Tree.witness (-67 / 192) true))
        (Tree.split
          (Tree.witness (8 / 5) false)
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.split
                  (Tree.witness (-21 / 64) true)
                  (Tree.witness (192 / 127) false)))
              (Tree.witness (192 / 127) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 61) false)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (8 / 5) false))
            (Tree.witness (1 / 6) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.split
                    (Tree.witness (192 / 121) false)
                    (Tree.witness (-67 / 192) true)))
                (Tree.witness (5 / 48) false))
              (Tree.split
                (Tree.witness (-71 / 192) true)
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (48 / 31) false))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-23 / 64) true)))))))
        (Tree.split
          (Tree.witness (96 / 61) false)
          (Tree.split
            (Tree.witness (96 / 61) false)
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (96 / 65) false))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 133) false)
          (Tree.witness (-27 / 64) true))
        (Tree.witness (192 / 131) false))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 45) false)
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.witness (-3 / 8) true)))
        (Tree.witness (16 / 11) false))))

private theorem cover6RLRLLLRLL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover6RLRLLLRLLTree (by decide +kernel)

private def cover6RLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (32 / 21) false))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-5 / 16) true)))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 127) false))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (3 / 32) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 64) false)
          (Tree.witness (-79 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.witness (64 / 47) false)
                (Tree.witness (11 / 64) false))))
          (Tree.witness (-73 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (31 / 192) false)
          (Tree.witness (-73 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 67) false)
            (Tree.witness (1 / 6) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 64) true)
                  (Tree.witness (16 / 11) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-25 / 64) true))
                  (Tree.witness (192 / 133) false)))
              (Tree.witness (32 / 23) false))
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.witness (25 / 192) false))))))))

private theorem cover6RLRLLLRLR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover6RLRLLLRLRTree (by decide +kernel)


private theorem cover6RLRLLLRL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6RLRLLLRLL) (hr.symm ▸ cover6RLRLLLRLR)

private def cover6RLRLLLRRLLLLTree : Tree :=
  (Tree.witness (-37 / 96) true)

private theorem cover6RLRLLLRRLLLL : Exterior false false true (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover6RLRLLLRRLLLLTree (by decide +kernel)

private def cover6RLRLLLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.witness (192 / 125) false))
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.witness (96 / 65) false)))
      (Tree.witness (-19 / 48) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-67 / 192) true)
        (Tree.split
          (Tree.witness (-35 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.witness (1 / 16) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 8) true)
                    (Tree.witness (96 / 65) false))
                  (Tree.witness (7 / 192) false))
                (Tree.witness (192 / 131) false))
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.split
                  (Tree.witness (-73 / 192) true)
                  (Tree.witness (1 / 32) false)))))))
      (Tree.witness (-73 / 192) true)))

private theorem cover6RLRLLLRRLLLRL : Exterior false false true (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover6RLRLLLRRLLLRLTree (by decide +kernel)

private def cover6RLRLLLRRLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-83 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-79 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.witness (64 / 43) false)))
          (Tree.witness (-83 / 192) true)))
      (Tree.split
        (Tree.witness (-11 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.witness (16 / 11) false))
            (Tree.split
              (Tree.witness (-41 / 96) true)
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.split
                    (Tree.witness (-37 / 48) true)
                    (Tree.witness (-83 / 192) true))))))
          (Tree.witness (-11 / 24) true)))))

private theorem cover6RLRLLLRRLLLRRLLL : Exterior false false true (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) 1 cover6RLRLLLRRLLLRRLLLTree (by decide +kernel)

private def cover6RLRLLLRRLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-13 / 32) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 16) true)
              (Tree.witness (192 / 127) false))
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.witness (96 / 65) false)))
          (Tree.witness (-11 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 48) true)
              (Tree.witness (192 / 133) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 192) false)
                    (Tree.witness (-27 / 64) true))
                  (Tree.witness (7 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 24) false)
                    (Tree.witness (-85 / 192) true))
                  (Tree.witness (7 / 192) false)))
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.witness (-49 / 64) true))))
          (Tree.split
            (Tree.witness (-5 / 12) true)
            (Tree.split
              (Tree.witness (-83 / 192) true)
              (Tree.witness (64 / 43) false)))))
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-3 / 4) true)
                  (Tree.split
                    (Tree.witness (-19 / 24) true)
                    (Tree.witness (64 / 45) false)))
                (Tree.witness (-25 / 32) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-149 / 192) true)
                    (Tree.witness (-15 / 32) true))
                  (Tree.witness (3 / 64) false))
                (Tree.witness (-37 / 48) true))
              (Tree.witness (-19 / 24) true)))
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-89 / 192) true)
              (Tree.split
                (Tree.witness (96 / 67) false)
                (Tree.witness (-139 / 192) true))))))))

private theorem cover6RLRLLLRRLLLRRLLR : Exterior false false true (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) 1 cover6RLRLLLRRLLLRRLLRTree (by decide +kernel)


private theorem cover6RLRLLLRRLLLRRLL : Exterior false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover6RLRLLLRRLLLRRLLL) (hr.symm ▸ cover6RLRLLLRRLLLRRLLR)

private def cover6RLRLLLRRLLLRRLRTree : Tree :=
  (Tree.witness (-15 / 32) true)

private theorem cover6RLRLLLRRLLLRRLR : Exterior false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover6RLRLLLRRLLLRRLRTree (by decide +kernel)


private theorem cover6RLRLLLRRLLLRRL : Exterior false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover6RLRLLLRRLLLRRLL) (hr.symm ▸ cover6RLRLLLRRLLLRRLR)

private def cover6RLRLLLRRLLLRRRLLLTree : Tree :=
  (Tree.witness (-13 / 32) true)

private theorem cover6RLRLLLRRLLLRRRLLL : Exterior false false true (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 cover6RLRLLLRRLLLRRRLLLTree (by decide +kernel)

private def cover6RLRLLLRRLLLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.witness (192 / 137) false)))
      (Tree.witness (-13 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-3 / 8) true)
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.split
            (Tree.witness (-23 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 96) false)
                (Tree.witness (-37 / 96) true))
              (Tree.witness (-35 / 96) true)))))
      (Tree.witness (-77 / 192) true)))

private theorem cover6RLRLLLRRLLLRRRLLRL : Exterior false false true (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 cover6RLRLLLRRLLLRRRLLRLTree (by decide +kernel)

private def cover6RLRLLLRRLLLRRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.witness (32 / 23) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.witness (32 / 23) false)))
                (Tree.witness (-77 / 192) true)))))
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 67) false)
                  (Tree.witness (-37 / 48) true))
                (Tree.witness (-77 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-25 / 64) true)
                    (Tree.witness (64 / 45) false))
                  (Tree.split
                    (Tree.witness (-73 / 192) true)
                    (Tree.witness (-13 / 16) true)))
                (Tree.witness (-37 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.witness (-19 / 48) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-37 / 96) true)
                    (Tree.witness (-155 / 192) true))
                  (Tree.witness (-155 / 192) true))
                (Tree.witness (-3 / 8) true))))))
      (Tree.witness (-5 / 12) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-77 / 192) true)
          (Tree.split
            (Tree.witness (-71 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-71 / 192) true)
                  (Tree.split
                    (Tree.witness (-37 / 96) true)
                    (Tree.split
                      (Tree.witness (-35 / 96) true)
                      (Tree.witness (-151 / 192) true))))
                (Tree.witness (-19 / 48) true))
              (Tree.witness (-35 / 96) true))))
        (Tree.split
          (Tree.witness (-25 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 48) true)
                  (Tree.witness (1 / 24) false))
                (Tree.witness (-37 / 96) true))
              (Tree.witness (-67 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-73 / 192) true)
                    (Tree.witness (-13 / 16) true))
                  (Tree.witness (-13 / 16) true))
                (Tree.witness (-3 / 8) true))
              (Tree.split
                (Tree.witness (1 / 24) false)
                (Tree.witness (-3 / 8) true))))))
      (Tree.witness (-13 / 32) true)))

private theorem cover6RLRLLLRRLLLRRRLLRR : Exterior false false true (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 3 cover6RLRLLLRRLLLRRRLLRRTree (by decide +kernel)


private theorem cover6RLRLLLRRLLLRRRLLR : Exterior false false true (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (7 / 8), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-1 / 8), (0), (7 / 8), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 2 (hl.symm ▸ cover6RLRLLLRRLLLRRRLLRL) (hr.symm ▸ cover6RLRLLLRRLLLRRRLLRR)


private theorem cover6RLRLLLRRLLLRRRLL : Exterior false false true (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 4), (-1 / 8), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 8), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 (hl.symm ▸ cover6RLRLLLRRLLLRRRLLL) (hr.symm ▸ cover6RLRLLLRRLLLRRRLLR)

private def cover6RLRLLLRRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-3 / 8) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-73 / 192) true)
              (Tree.split
                (Tree.witness (192 / 137) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 45) false)
                      (Tree.witness (-77 / 96) true))
                    (Tree.witness (16 / 11) false))
                  (Tree.witness (5 / 96) false))))
            (Tree.witness (1 / 32) false))
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.split
              (Tree.witness (-13 / 32) true)
              (Tree.split
                (Tree.witness (192 / 131) false)
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.split
                    (Tree.witness (5 / 192) false)
                    (Tree.witness (-13 / 32) true)))))))
        (Tree.split
          (Tree.witness (1 / 32) false)
          (Tree.split
            (Tree.witness (-25 / 64) true)
            (Tree.witness (5 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 8) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-49 / 64) true)
                    (Tree.witness (-41 / 96) true))
                  (Tree.split
                    (Tree.witness (1 / 24) false)
                    (Tree.witness (-79 / 192) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 96) true)
                    (Tree.split
                      (Tree.witness (192 / 137) false)
                      (Tree.witness (-19 / 24) true)))
                  (Tree.split
                    (Tree.witness (-155 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-77 / 192) true)
                        (Tree.witness (-77 / 96) true))
                      (Tree.witness (-51 / 64) true))))
                (Tree.witness (-19 / 24) true)))
            (Tree.witness (1 / 24) false))
          (Tree.split
            (Tree.witness (-19 / 48) true)
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 48) true)
                      (Tree.witness (-51 / 64) true))
                    (Tree.witness (-83 / 192) true))
                  (Tree.split
                    (Tree.witness (1 / 32) false)
                    (Tree.witness (-79 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-77 / 96) true)
                    (Tree.witness (-43 / 96) true))
                  (Tree.split
                    (Tree.witness (-155 / 192) true)
                    (Tree.witness (-5 / 12) true)))))))
        (Tree.split
          (Tree.witness (1 / 24) false)
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.witness (1 / 32) false))))))

private theorem cover6RLRLLLRRLLLRRRLR : Exterior false false true (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) :=
  check_sound false false true (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 1 cover6RLRLLLRRLLLRRRLRTree (by decide +kernel)


private theorem cover6RLRLLLRRLLLRRRL : Exterior false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) 0 (hl.symm ▸ cover6RLRLLLRRLLLRRRLL) (hr.symm ▸ cover6RLRLLLRRLLLRRRLR)

private def cover6RLRLLLRRLLLRRRRTree : Tree :=
  (Tree.witness (-79 / 192) true)

private theorem cover6RLRLLLRRLLLRRRR : Exterior false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) 0 cover6RLRLLLRRLLLRRRRTree (by decide +kernel)


private theorem cover6RLRLLLRRLLLRRR : Exterior false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 (hl.symm ▸ cover6RLRLLLRRLLLRRRL) (hr.symm ▸ cover6RLRLLLRRLLLRRRR)


private theorem cover6RLRLLLRRLLLRR : Exterior false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover6RLRLLLRRLLLRRL) (hr.symm ▸ cover6RLRLLLRRLLLRRR)


private theorem cover6RLRLLLRRLLLR : Exterior false false true (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover6RLRLLLRRLLLRL) (hr.symm ▸ cover6RLRLLLRRLLLRR)


private theorem cover6RLRLLLRRLLL : Exterior false false true (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover6RLRLLLRRLLLL) (hr.symm ▸ cover6RLRLLLRRLLLR)

private def cover6RLRLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-71 / 192) true)
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.witness (11 / 192) false)))
        (Tree.witness (-25 / 64) true))
      (Tree.split
        (Tree.witness (7 / 96) false)
        (Tree.witness (-73 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.witness (-96) false))
        (Tree.witness (-83 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 64) true)
          (Tree.witness (5 / 96) false))
        (Tree.witness (-13 / 32) true))))

private theorem cover6RLRLLLRRLLRL : Exterior false false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 cover6RLRLLLRRLLRLTree (by decide +kernel)

private def cover6RLRLLLRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 125) false)
              (Tree.witness (1 / 16) false))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 24) false)
                (Tree.witness (-5 / 12) true))
              (Tree.witness (11 / 192) false)))
          (Tree.split
            (Tree.witness (64 / 41) false)
            (Tree.split
              (Tree.witness (32 / 21) false)
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.witness (192 / 127) false)))))
        (Tree.witness (7 / 192) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 32) true)
          (Tree.witness (192 / 125) false))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.witness (-85 / 192) true))))
          (Tree.witness (192 / 125) false))))
    (Tree.split
      (Tree.witness (1 / 24) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 96) true)
          (Tree.split
            (Tree.witness (64 / 43) false)
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.witness (-77 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.witness (1 / 24) false))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 192) false)
                (Tree.witness (-5 / 12) true))
              (Tree.witness (7 / 192) false)))
          (Tree.split
            (Tree.witness (64 / 43) false)
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.witness (5 / 192) false)))))))

private theorem cover6RLRLLLRRLLRRL : Exterior false false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 cover6RLRLLLRRLLRRLTree (by decide +kernel)

private def cover6RLRLLLRRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 96) false)
              (Tree.witness (-89 / 192) true))
            (Tree.split
              (Tree.witness (1 / 32) false)
              (Tree.witness (-13 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 64) true)
                (Tree.witness (5 / 192) false))
              (Tree.witness (-101 / 192) true))
            (Tree.split
              (Tree.witness (7 / 192) false)
              (Tree.witness (-41 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 32) false)
                  (Tree.witness (-73 / 96) true))
                (Tree.witness (1 / 96) false))
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.witness (5 / 192) false)))
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (192 / 131) false))
                (Tree.witness (1 / 64) false))))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-25 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-83 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-155 / 192) true)
                        (Tree.witness (-83 / 192) true)))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (1 / 64) false))))))
      (Tree.witness (1 / 48) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-15 / 32) true)
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.witness (-11 / 24) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-91 / 192) true)
            (Tree.split
              (Tree.witness (96) false)
              (Tree.witness (-31 / 64) true)))
          (Tree.witness (-83 / 192) true))
        (Tree.split
          (Tree.witness (192 / 131) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.witness (-49 / 96) true)))))))

private theorem cover6RLRLLLRRLLRRRL : Exterior false false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) 4 cover6RLRLLLRRLLRRRLTree (by decide +kernel)

private def cover6RLRLLLRRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 24) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-5 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-77 / 192) true)
                (Tree.witness (5 / 192) false))
              (Tree.witness (-43 / 96) true))
            (Tree.split
              (Tree.witness (5 / 192) false)
              (Tree.witness (-27 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-27 / 64) true)
                (Tree.split
                  (Tree.witness (-41 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 133) false)
                      (Tree.witness (1 / 96) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-151 / 192) true)
                        (Tree.witness (-97 / 192) true))
                      (Tree.witness (1 / 96) false)))))
              (Tree.witness (-23 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 48) true)
                (Tree.witness (1 / 192) false))
              (Tree.witness (-7 / 16) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (-85 / 192) true))
            (Tree.witness (1 / 32) false))
          (Tree.witness (32) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 192) false)
              (Tree.witness (16 / 11) false))
            (Tree.witness (1 / 64) false))
          (Tree.split
            (Tree.split
              (Tree.witness (0) false)
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.witness (1 / 96) false)))
            (Tree.witness (1 / 96) false))))))

private theorem cover6RLRLLLRRLLRRRR : Exterior false false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 4 cover6RLRLLLRRLLRRRRTree (by decide +kernel)


private theorem cover6RLRLLLRRLLRRR : Exterior false false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-1), (-3 / 4), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-3 / 4), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 3 (hl.symm ▸ cover6RLRLLLRRLLRRRL) (hr.symm ▸ cover6RLRLLLRRLLRRRR)


private theorem cover6RLRLLLRRLLRR : Exterior false false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (3 / 4), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (3 / 4), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 2 (hl.symm ▸ cover6RLRLLLRRLLRRL) (hr.symm ▸ cover6RLRLLLRRLLRRR)


private theorem cover6RLRLLLRRLLR : Exterior false false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover6RLRLLLRRLLRL) (hr.symm ▸ cover6RLRLLLRRLLRR)


private theorem cover6RLRLLLRRLL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover6RLRLLLRRLLL) (hr.symm ▸ cover6RLRLLLRRLLR)

private def cover6RLRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-85 / 192) true)
    (Tree.split
      (Tree.witness (-83 / 192) true)
      (Tree.split
        (Tree.witness (32 / 23) false)
        (Tree.witness (-83 / 192) true))))

private theorem cover6RLRLLLRRLR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover6RLRLLLRRLRTree (by decide +kernel)


private theorem cover6RLRLLLRRL : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover6RLRLLLRRLL) (hr.symm ▸ cover6RLRLLLRRLR)

private def cover6RLRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-25 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (7 / 192) false))
              (Tree.witness (-37 / 96) true))
            (Tree.witness (-71 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 48) true)
                (Tree.witness (1 / 32) false))
              (Tree.witness (-13 / 32) true))
            (Tree.witness (-3 / 8) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 32) false)
              (Tree.witness (-77 / 192) true))
            (Tree.witness (-3 / 8) true)))
        (Tree.split
          (Tree.witness (3 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.split
                    (Tree.witness (5 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (1 / 192) false)
                        (Tree.witness (-27 / 64) true))
                      (Tree.witness (-71 / 192) true))))
                (Tree.witness (1 / 96) false)))
            (Tree.witness (-1 / 192) false)))))
    (Tree.split
      (Tree.witness (-27 / 64) true)
      (Tree.split
        (Tree.witness (-5 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-79 / 192) true)
                (Tree.split
                  (Tree.witness (-79 / 192) true)
                  (Tree.split
                    (Tree.witness (32 / 23) false)
                    (Tree.witness (-19 / 48) true))))
              (Tree.witness (-43 / 96) true))
            (Tree.witness (-19 / 48) true))
          (Tree.witness (-13 / 32) true)))))

private theorem cover6RLRLLLRRR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover6RLRLLLRRRTree (by decide +kernel)


private theorem cover6RLRLLLRR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover6RLRLLLRRL) (hr.symm ▸ cover6RLRLLLRRR)


private theorem cover6RLRLLLR : Exterior false false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover6RLRLLLRL) (hr.symm ▸ cover6RLRLLLRR)


private theorem cover6RLRLLL : Exterior false false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover6RLRLLLL) (hr.symm ▸ cover6RLRLLLR)

public theorem cover6RLRLLL_checked : Exterior false false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover6RLRLLL

end CFM.Six.PhaseCover
