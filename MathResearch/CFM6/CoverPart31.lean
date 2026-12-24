module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1RRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (19 / 24) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (157 / 192) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-109 / 192) true)
          (Tree.witness (151 / 192) false))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (53 / 64) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-64 / 13) false)
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (139 / 192) false))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover1RRLLLL : Exterior true true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 cover1RRLLLLTree (by decide +kernel)

private def cover1RRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1 / 32) false))
                (Tree.witness (-17 / 24) true))
              (Tree.witness (-47 / 64) true)))
          (Tree.split
            (Tree.witness (-3 / 64) false)
            (Tree.split
              (Tree.witness (-5 / 192) false)
              (Tree.witness (-23 / 32) true)))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover1RRLLLRL : Exterior true true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover1RRLLLRLTree (by decide +kernel)

private def cover1RRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (175 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (173 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (161 / 192) false)
                (Tree.witness (-8 / 5) true))
              (Tree.split
                (Tree.witness (157 / 192) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 24) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (37 / 48) false)
                    (Tree.split
                      (Tree.witness (-5 / 192) false)
                      (Tree.witness (73 / 96) false)))))
              (Tree.witness (-17 / 24) true))
            (Tree.witness (25 / 32) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (13 / 16) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (55 / 64) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 192) false)
                      (Tree.witness (25 / 32) false))
                    (Tree.witness (-1 / 48) false))))
              (Tree.split
                (Tree.witness (151 / 192) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (19 / 24) false))))
            (Tree.witness (13 / 16) false))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-96 / 19) false)
              (Tree.witness (-137 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-64 / 11) false))
                    (Tree.split
                      (Tree.witness (-133 / 192) true)
                      (Tree.witness (-32 / 5) false))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-192 / 35) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.split
                      (Tree.witness (-47 / 64) true)
                      (Tree.witness (149 / 192) false))))
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-17 / 24) true))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover1RRLLLRR : Exterior true true false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 2 cover1RRLLLRRTree (by decide +kernel)


private theorem cover1RRLLLR : Exterior true true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover1RRLLLRL) (hr.symm ▸ cover1RRLLLRR)


private theorem cover1RRLLL : Exterior true true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1RRLLLL) (hr.symm ▸ cover1RRLLLR)

private def cover1RRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 96) false)
              (Tree.split
                (Tree.witness (-1 / 96) false)
                (Tree.witness (-101 / 192) true)))
            (Tree.witness (45 / 64) false))
          (Tree.witness (-5 / 192) false))
        (Tree.witness (-5 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.witness (-47 / 96) true))
                (Tree.witness (-37 / 64) true))
              (Tree.witness (-101 / 192) true)))
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-11 / 192) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1 / 16) false))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (-95 / 192) true)
          (Tree.witness (-1 / 16) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (43 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 48) false)
              (Tree.witness (-151 / 192) true))
            (Tree.witness (11 / 16) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 96) false)
              (Tree.witness (29 / 48) false))
            (Tree.witness (119 / 192) false))
          (Tree.witness (-5 / 96) false)))
      (Tree.split
        (Tree.witness (-113 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-113 / 192) true)
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.witness (109 / 192) false)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-1 / 16) false)
              (Tree.split
                (Tree.witness (19 / 32) false)
                (Tree.witness (-60607241 / 100000000) true))))))))

private theorem cover1RRLLRLL : Exterior true true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover1RRLLRLLTree (by decide +kernel)

private def cover1RRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (17 / 24) false)
    (Tree.split
      (Tree.witness (127 / 192) false)
      (Tree.witness (-5 / 96) false)))

private theorem cover1RRLLRLRLL : Exterior true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) 4 cover1RRLLRLRLLTree (by decide +kernel)

private def cover1RRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (131 / 192) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (65 / 96) false)
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 48) false)
                    (Tree.witness (-17 / 32) true))
                  (Tree.witness (125 / 192) false))))))
        (Tree.split
          (Tree.witness (125 / 192) false)
          (Tree.witness (-49 / 96) true)))
      (Tree.witness (133 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (139 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (0) false)
                  (Tree.witness (-17 / 24) true))
                (Tree.witness (139 / 192) false)))
            (Tree.witness (-1 / 32) false))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-101 / 192) true)
                (Tree.split
                  (Tree.witness (-64 / 9) false)
                  (Tree.split
                    (Tree.witness (21 / 32) false)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-1 / 96) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-96 / 13) false)))))
        (Tree.split
          (Tree.witness (17 / 24) false)
          (Tree.witness (-2 / 3) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (133 / 192) false)
          (Tree.witness (-64 / 9) false))
        (Tree.split
          (Tree.witness (127 / 192) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (61 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 25) false)
                  (Tree.witness (-49 / 64) true))
                (Tree.witness (31 / 48) false))))))))

private theorem cover1RRLLRLRLRL : Exterior true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) 0 cover1RRLLRLRLRLTree (by decide +kernel)

private def cover1RRLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (121 / 192) false)
            (Tree.witness (-89 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-33 / 64) true)
                (Tree.witness (39 / 64) false))
              (Tree.split
                (Tree.witness (-17 / 32) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 192) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (5 / 8) false))))
            (Tree.witness (-95 / 192) true)))
        (Tree.split
          (Tree.witness (115 / 192) false)
          (Tree.witness (-97 / 192) true)))
      (Tree.witness (59 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 32) false)
        (Tree.split
          (Tree.witness (-5 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.split
                  (Tree.witness (-1 / 24) false)
                  (Tree.witness (-107 / 192) true)))
              (Tree.witness (-5 / 64) false))
            (Tree.witness (-17 / 192) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-3 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 7) false)
                  (Tree.split
                    (Tree.witness (-5 / 96) false)
                    (Tree.witness (-192 / 23) false)))
                (Tree.witness (121 / 192) false))
              (Tree.witness (-48 / 5) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 16) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 192) false)
                    (Tree.witness (-192 / 23) false))
                  (Tree.witness (-5 / 96) false)))
              (Tree.witness (-7 / 96) false))))
        (Tree.split
          (Tree.witness (-11 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 48) false)
              (Tree.split
                (Tree.witness (-1 / 16) false)
                (Tree.witness (59 / 96) false)))
            (Tree.witness (-1 / 16) false))))))

private theorem cover1RRLLRLRLRR : Exterior true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) 0 cover1RRLLRLRLRRTree (by decide +kernel)


private theorem cover1RRLLRLRLR : Exterior true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1RRLLRLRLRL) (hr.symm ▸ cover1RRLLRLRLRR)


private theorem cover1RRLLRLRL : Exterior true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1RRLLRLRLL) (hr.symm ▸ cover1RRLLRLRLR)

private def cover1RRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (21 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.witness (21 / 32) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (127 / 192) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-41 / 48) true))
          (Tree.witness (2 / 3) false)))
      (Tree.split
        (Tree.witness (37 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 96) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-35 / 64) true)))
            (Tree.witness (37 / 64) false))
          (Tree.witness (113 / 192) false)))))

private theorem cover1RRLLRLRR : Exterior true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover1RRLLRLRRTree (by decide +kernel)


private theorem cover1RRLLRLR : Exterior true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RRLLRLRL) (hr.symm ▸ cover1RRLLRLRR)


private theorem cover1RRLLRL : Exterior true true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RRLLRLL) (hr.symm ▸ cover1RRLLRLR)

private def cover1RRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-5 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 192) false)
              (Tree.witness (-35 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 64) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1 / 16) false)))
              (Tree.split
                (Tree.witness (-11 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (-5 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 96) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1 / 12) false)))
              (Tree.split
                (Tree.witness (-17 / 192) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-19 / 192) false))))))
        (Tree.witness (-17 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 96) false)
              (Tree.witness (-5 / 6) true))
            (Tree.witness (-155 / 192) true))
          (Tree.split
            (Tree.witness (-7 / 192) false)
            (Tree.split
              (Tree.witness (-1 / 16) false)
              (Tree.witness (-167 / 192) true))))
        (Tree.witness (-5 / 64) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-139 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 12) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-19 / 24) true)))
        (Tree.witness (-1 / 12) false))))

private theorem cover1RRLLRRL : Exterior true true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 cover1RRLLRRLTree (by decide +kernel)

private def cover1RRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 192) false)
          (Tree.witness (45 / 64) false))
        (Tree.witness (-5 / 192) false))
      (Tree.witness (-13 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1 / 32) false)
                    (Tree.witness (-96 / 13) false))
                  (Tree.witness (-1 / 32) false))
                (Tree.witness (-13 / 192) false))
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-3 / 64) false)
                    (Tree.witness (-64 / 9) false))
                  (Tree.witness (-3 / 64) false))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.split
                    (Tree.witness (-19 / 24) true)
                    (Tree.split
                      (Tree.witness (-7 / 192) false)
                      (Tree.witness (-13 / 16) true))))
                (Tree.witness (-5 / 64) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-1 / 16) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 5) false)
                (Tree.witness (-1 / 24) false))
              (Tree.witness (-192 / 29) false))
            (Tree.split
              (Tree.witness (45 / 64) false)
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 13) false)
                      (Tree.witness (-51 / 64) true))
                    (Tree.witness (-192 / 25) false))
                  (Tree.witness (-48 / 5) false))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 24) false)
              (Tree.split
                (Tree.witness (-64 / 9) false)
                (Tree.witness (-1 / 16) false)))
            (Tree.split
              (Tree.witness (-11 / 192) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-5 / 64) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 13) false)
                (Tree.witness (-13 / 192) false))
              (Tree.witness (-64 / 9) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (35 / 48) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 192) false)
                      (Tree.witness (23 / 32) false))
                    (Tree.witness (137 / 192) false)))
                (Tree.witness (-5 / 64) false))
              (Tree.split
                (Tree.witness (-96 / 13) false)
                (Tree.split
                  (Tree.witness (-32 / 3) false)
                  (Tree.split
                    (Tree.witness (-7 / 96) false)
                    (Tree.witness (-96 / 11) false))))))))
      (Tree.witness (-5 / 96) false)))

private theorem cover1RRLLRRRL : Exterior true true false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) 3 cover1RRLLRRRLTree (by decide +kernel)

private def cover1RRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (45 / 64) false)
      (Tree.witness (-1 / 32) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 6) true)
          (Tree.split
            (Tree.split
              (Tree.witness (127 / 192) false)
              (Tree.witness (-5 / 6) true))
            (Tree.witness (-167 / 192) true)))
        (Tree.split
          (Tree.witness (-5 / 6) true)
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 16) false)
              (Tree.witness (-53 / 64) true))
            (Tree.witness (-167 / 192) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 64) false)
            (Tree.witness (-83 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 32) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (59 / 96) false)
                  (Tree.witness (-19 / 192) false))
                (Tree.witness (-23 / 192) false)))
            (Tree.witness (37 / 64) false)))
        (Tree.split
          (Tree.witness (-11 / 96) false)
          (Tree.split
            (Tree.witness (-11 / 96) false)
            (Tree.witness (-181 / 192) true))))))

private theorem cover1RRLLRRRR : Exterior true true false (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 3 cover1RRLLRRRRTree (by decide +kernel)


private theorem cover1RRLLRRR : Exterior true true false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RRLLRRRL) (hr.symm ▸ cover1RRLLRRRR)


private theorem cover1RRLLRR : Exterior true true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RRLLRRL) (hr.symm ▸ cover1RRLLRRR)


private theorem cover1RRLLR : Exterior true true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1RRLLRL) (hr.symm ▸ cover1RRLLRR)


private theorem cover1RRLL : Exterior true true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1RRLLL) (hr.symm ▸ cover1RRLLR)

private def cover1RRLRLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover1RRLRL : Exterior true true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 cover1RRLRLTree (by decide +kernel)

private def cover1RRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-115 / 192) true)
      (Tree.witness (-23 / 32) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover1RRLRRLL : Exterior true true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover1RRLRRLLTree (by decide +kernel)

private def cover1RRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-96 / 11) false)
              (Tree.witness (-31 / 48) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-96 / 11) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.witness (-113 / 192) true))
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (29 / 48) false)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (59 / 96) false)))
                  (Tree.split
                    (Tree.witness (37 / 64) false)
                    (Tree.split
                      (Tree.witness (-55 / 96) true)
                      (Tree.witness (113 / 192) false))))
                (Tree.witness (192 / 47) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-53 / 96) true)
                    (Tree.witness (-48 / 5) false))
                  (Tree.split
                    (Tree.witness (-35 / 64) true)
                    (Tree.split
                      (Tree.witness (-113 / 192) true)
                      (Tree.witness (-32 / 3) false))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.witness (-192 / 19) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-48 / 5) false))
                    (Tree.witness (-48 / 5) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 12) true)
                      (Tree.split
                        (Tree.witness (-192 / 19) false)
                        (Tree.split
                          (Tree.witness (9 / 16) false)
                          (Tree.witness (-60607241 / 100000000) true))))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-32 / 3) false)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-192 / 17) false))))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.split
        (Tree.witness (-5 / 6) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.witness (-157 / 192) true))
            (Tree.witness (48 / 13) true))
          (Tree.witness (-161 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (37 / 64) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-133 / 192) true)))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-83 / 96) true)))

private theorem cover1RRLRRLR : Exterior true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 cover1RRLRRLRTree (by decide +kernel)


private theorem cover1RRLRRL : Exterior true true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RRLRRLL) (hr.symm ▸ cover1RRLRRLR)

private def cover1RRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 192) false)
                  (Tree.witness (-3 / 4) true))
                (Tree.witness (-37 / 64) true)))))
        (Tree.witness (-51 / 64) true))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 19) false)
            (Tree.split
              (Tree.witness (-49 / 64) true)
              (Tree.witness (-192 / 23) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 13) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-51 / 64) true)
                    (Tree.witness (-3 / 32) false))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-64 / 5) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 7) false)
                (Tree.split
                  (Tree.witness (-5 / 64) false)
                  (Tree.witness (-167 / 192) true)))
              (Tree.witness (-64 / 5) false))))
        (Tree.witness (-85 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-167 / 192) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.witness (-192 / 13) false)
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.witness (-5 / 48) false)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-91 / 96) true)))
            (Tree.split
              (Tree.witness (-13 / 16) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-85 / 96) true)
                    (Tree.witness (-1 / 8) false))
                  (Tree.witness (-181 / 192) true))
                (Tree.witness (-185 / 192) true)))))
        (Tree.witness (-11 / 12) true))))

private theorem cover1RRLRRR : Exterior true true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover1RRLRRRTree (by decide +kernel)


private theorem cover1RRLRR : Exterior true true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1RRLRRL) (hr.symm ▸ cover1RRLRRR)


private theorem cover1RRLR : Exterior true true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1RRLRL) (hr.symm ▸ cover1RRLRR)


private theorem cover1RRL : Exterior true true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1RRLL) (hr.symm ▸ cover1RRLR)

private def cover1RRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-137 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-3) false))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 4) true)
                (Tree.witness (48) true))
              (Tree.witness (-3 / 4) true))
            (Tree.witness (-49 / 64) true)))
        (Tree.witness (-11 / 16) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-96 / 29) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-35 / 48) true))
          (Tree.witness (-37 / 48) true))
        (Tree.witness (-17 / 24) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 31) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 67) false)
                    (Tree.witness (-169 / 192) true))
                  (Tree.witness (16) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (133 / 192) false)
                  (Tree.witness (-23 / 32) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 65) false)
                    (Tree.witness (-55 / 64) true))
                  (Tree.split
                    (Tree.witness (-96 / 31) false)
                    (Tree.witness (-77 / 96) true)))))
            (Tree.witness (-19 / 24) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-192 / 49) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-64 / 17) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.split
                (Tree.witness (-37 / 48) true)
                (Tree.split
                  (Tree.witness (-96 / 23) false)
                  (Tree.witness (-37 / 48) true))))
            (Tree.witness (-157 / 192) true))))))

private theorem cover1RRRLLL : Exterior true true false (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover1RRRLLLTree (by decide +kernel)

private def cover1RRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-47 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.witness (-192 / 59) false)))
            (Tree.split
              (Tree.witness (64 / 19) false)
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.split
                  (Tree.witness (16 / 5) false)
                  (Tree.split
                    (Tree.witness (-16 / 5) false)
                    (Tree.witness (-37 / 48) true))))))
          (Tree.witness (-149 / 192) true))
        (Tree.witness (-67 / 96) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 4) true)
            (Tree.split
              (Tree.witness (-73 / 96) true)
              (Tree.split
                (Tree.witness (-47 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-19 / 24) true)
                        (Tree.split
                          (Tree.witness (-149 / 192) true)
                          (Tree.witness (-16 / 5) false)))
                      (Tree.witness (32 / 9) false))
                    (Tree.witness (-161 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-143 / 192) true)
                      (Tree.split
                        (Tree.witness (-49 / 64) true)
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-192 / 55) false))))
                    (Tree.witness (-79 / 96) true))))))
          (Tree.witness (-161 / 192) true))
        (Tree.witness (-145 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 19) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 61) false)
                    (Tree.witness (-173 / 192) true))
                  (Tree.split
                    (Tree.witness (-96 / 29) false)
                    (Tree.witness (-27 / 32) true)))
                (Tree.witness (-192 / 59) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) true)
                    (Tree.witness (-59 / 64) true))
                  (Tree.witness (-32 / 9) false))
                (Tree.witness (-16 / 5) false))))
          (Tree.witness (-43 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-96 / 23) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-32 / 9) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 49) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-96 / 25) false))))
          (Tree.witness (-55 / 64) true)))))

private theorem cover1RRRLLR : Exterior true true false (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound true true false (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 cover1RRRLLRTree (by decide +kernel)


private theorem cover1RRRLL : Exterior true true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover1RRRLLL) (hr.symm ▸ cover1RRRLLR)

private def cover1RRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-151 / 192) true)
            (Tree.split
              (Tree.witness (37 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 8) false)
                  (Tree.witness (-15 / 16) true))
                (Tree.witness (-181 / 192) true))))
          (Tree.split
            (Tree.witness (-155 / 192) true)
            (Tree.split
              (Tree.witness (35 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (37 / 64) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-83 / 96) true))
                (Tree.witness (-7 / 8) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-27 / 32) true)
                  (Tree.split
                    (Tree.witness (-5 / 6) true)
                    (Tree.witness (16 / 7) false)))
                (Tree.witness (-57 / 64) true))
              (Tree.witness (-43 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (39 / 64) false)
                  (Tree.split
                    (Tree.witness (-63 / 64) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (109 / 192) false)
                        (Tree.witness (-31 / 32) true))
                      (Tree.witness (109 / 192) false))))
                (Tree.witness (-63 / 64) true))
              (Tree.witness (-63 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 29) false)
                (Tree.witness (-167 / 192) true))
              (Tree.witness (-167 / 192) true))
            (Tree.split
              (Tree.witness (109 / 192) false)
              (Tree.witness (-59 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (41 / 64) false)
          (Tree.split
            (Tree.witness (-163 / 192) true)
            (Tree.witness (53 / 96) false)))
        (Tree.split
          (Tree.witness (-179 / 192) true)
          (Tree.witness (-43 / 48) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-167 / 192) true)
          (Tree.witness (-5 / 6) true))
        (Tree.split
          (Tree.witness (-179 / 192) true)
          (Tree.witness (-29 / 32) true)))
      (Tree.witness (-57 / 64) true)))

private theorem cover1RRRLR : Exterior true true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) 0 cover1RRRLRTree (by decide +kernel)


private theorem cover1RRRL : Exterior true true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover1RRRLL) (hr.symm ▸ cover1RRRLR)

private def cover1RRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-3 / 4) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-77 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-83 / 96) true)
                    (Tree.witness (64 / 33) false))
                  (Tree.witness (-61 / 64) true))
                (Tree.witness (-61 / 64) true)))
            (Tree.witness (-59 / 64) true)))
        (Tree.witness (-7 / 8) true))
      (Tree.witness (-85 / 96) true)))

private theorem cover1RRRR : Exterior true true false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) :=
  check_sound true true false (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 cover1RRRRTree (by decide +kernel)


private theorem cover1RRR : Exterior true true false (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (0), (1), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1RRRL) (hr.symm ▸ cover1RRRR)


private theorem cover1RR : Exterior true true false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover1RRL) (hr.symm ▸ cover1RRR)

public theorem cover1RR_checked : Exterior true true false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := cover1RR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 38852541) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-192 / 149) false)))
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
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))))
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 32) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))))))
    (Tree.witness (-50000000 / 38852541) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-39 / 64) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (192 / 41) true))))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-39 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-39 / 64) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-39 / 64) true)))))
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-39 / 64) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (601 / 1024), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (601 / 1024), (67 / 256), (135 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRLTree : Tree :=
  (Tree.witness (-39 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (67 / 256), (269 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (67 / 256), (269 / 1024)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRRLTree : Tree :=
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
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-192 / 149) false)))
              (Tree.witness (192 / 41) true))))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-39 / 64) true))))))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRRL : Exterior false true false (⟨(-91 / 512), (-363 / 2048), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-363 / 2048), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-192 / 149) false)
            (Tree.witness (-39 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-39 / 64) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-60607241 / 100000000) true)))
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
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRRR : Exterior false true false (⟨(-363 / 2048), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-363 / 2048), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-363 / 2048), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) 0 = (⟨(-363 / 2048), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (67 / 256), (269 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 4 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (269 / 1024), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (601 / 1024), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (601 / 1024), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRRTree : Tree :=
  (Tree.witness (-192 / 149) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (531 / 1024), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (531 / 1024), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (531 / 1024), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLRTree : Tree :=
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))))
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
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-39 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLRLTree : Tree :=
  (Tree.split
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
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-60607241 / 100000000) true))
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
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-39 / 64) true))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-50000000 / 38852541) false))))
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
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-39 / 64) true)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true)))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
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
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 149) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-39 / 64) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLRR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (531 / 1024), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (531 / 1024), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLR : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (531 / 1024), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-91 / 512), (-181 / 1024), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-39 / 64) true)))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-39 / 64) true)))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-39 / 64) true)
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
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-39 / 64) true))
                  (Tree.witness (-39 / 64) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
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
            (Tree.witness (-39 / 64) true))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRRL : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-39 / 64) true)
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
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-39 / 64) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (531 / 1024), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (531 / 1024), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (265 / 512), (531 / 1024), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 = (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (531 / 1024), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-389 / 1024), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 = (⟨(-181 / 1024), (-45 / 256), (-389 / 1024), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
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
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.witness (-192 / 149) false))
                          (Tree.split
                            (Tree.witness (5 / 32) false)
                            (Tree.witness (-192 / 149) false)))))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-192 / 149) false)
                        (Tree.witness (15679283 / 100000000) false))))
                  (Tree.witness (-50000000 / 38852541) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-192 / 149) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-39 / 64) true)))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRL : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (135 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (135 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRRLTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-192 / 149) false)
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
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-39 / 64) true)))
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-39 / 64) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-50000000 / 38852541) false)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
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
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-192 / 149) false)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRRL : Exterior false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRRRTree : Tree :=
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
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.witness (-1638027 / 6250000) true))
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
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-39 / 64) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (5 / 32) false))))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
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
                  (Tree.witness (-39 / 64) true)
                  (Tree.witness (-192 / 149) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-192 / 149) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-39 / 64) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRRR : Exterior false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-91 / 512), (-181 / 1024), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 0 = (⟨(-181 / 1024), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (135 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (135 / 512), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRR : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (301 / 512), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 = (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (301 / 512), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRR_checked : Exterior false true false (⟨(-91 / 512), (-45 / 256), (-195 / 512), (-97 / 256), (265 / 512), (133 / 256), (75 / 128), (151 / 256), (67 / 256), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRRRLRRLRRLLLLRRRR
private def cover7LLRLRRRRLRRRLLLRLRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.witness (4) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 49) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (192 / 49) true)
                          (Tree.witness (-17 / 24) true))
                        (Tree.witness (4) true))
                      (Tree.split
                        (Tree.witness (7 / 64) false)
                        (Tree.split
                          (Tree.witness (192 / 49) true)
                          (Tree.witness (7 / 64) false)))))
                  (Tree.witness (192 / 47) true))
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.witness (4) true)))
              (Tree.split
                (Tree.witness (4) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.split
                        (Tree.witness (7 / 64) false)
                        (Tree.witness (-29 / 96) true))))
                  (Tree.witness (192 / 47) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.split
                    (Tree.witness (7 / 64) false)
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.witness (7 / 64) false))))
                (Tree.witness (19 / 192) false))
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (192 / 49) true))))))
        (Tree.witness (4) true))
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 24) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.witness (4) true))
                (Tree.witness (19 / 192) false)))
            (Tree.witness (19 / 192) false)))
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.split
              (Tree.witness (-143 / 192) true)
              (Tree.witness (4) true))))))
    (Tree.split
      (Tree.witness (96 / 25) true)
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (4) true)))
              (Tree.witness (-31 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (19 / 192) false))
              (Tree.witness (-31 / 96) true))))
        (Tree.witness (192 / 47) true))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLRLRLLLRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (32 / 21) false))
                (Tree.witness (19 / 192) false)))
            (Tree.witness (19 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.witness (5 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.witness (4) true))
            (Tree.split
              (Tree.witness (19 / 192) false)
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.witness (19 / 192) false))))))
      (Tree.witness (19 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-59 / 192) true)
        (Tree.witness (192 / 49) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 192) false)
              (Tree.witness (-31 / 96) true))
            (Tree.witness (-29 / 96) true)))
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (192 / 49) true)))))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 cover7LLRLRRRRLRRRLLLRLRLLLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.witness (-24 / 17) false))
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-45 / 64) true)))
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 49) true)
                    (Tree.split
                      (Tree.witness (7 / 64) false)
                      (Tree.witness (-7 / 24) true)))
                  (Tree.witness (-24 / 17) false))
                (Tree.witness (192 / 49) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.witness (-17 / 24) true))
                (Tree.witness (-137 / 192) true)))))
        (Tree.witness (-45 / 64) true))
      (Tree.witness (-137 / 192) true))
    (Tree.witness (-137 / 192) true))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (1 / 2), (17 / 32)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (1 / 2), (17 / 32)⟩ : Box) 0 cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 125) false)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (4) true)))
            (Tree.witness (-29 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 45) false)
                (Tree.witness (4) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.witness (-19 / 64) true)))
                  (Tree.witness (-17 / 24) true))
                (Tree.witness (-17 / 24) true)))
            (Tree.witness (96 / 25) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-17 / 24) true)
                      (Tree.witness (-29 / 96) true))
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-17 / 24) true)))
            (Tree.witness (192 / 127) false))))
      (Tree.witness (4) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-17 / 24) true))
            (Tree.witness (192 / 49) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-67 / 96) true)
                    (Tree.witness (-7 / 24) true)))
                (Tree.witness (-67 / 96) true))
              (Tree.witness (-45 / 64) true))
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (4) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (4) true))
              (Tree.witness (-67 / 96) true)))
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (96 / 25) true))
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (-137 / 192) true))))))
      (Tree.split
        (Tree.witness (4) true)
        (Tree.witness (-17 / 24) true))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLLR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (17 / 32), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (17 / 32), (9 / 16)⟩ : Box) 0 cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (1 / 2), (17 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (17 / 32), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (1 / 2), (9 / 16)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-24 / 17) false))
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-45 / 64) true)))
              (Tree.witness (7 / 64) false)))
          (Tree.witness (7 / 64) false))
        (Tree.witness (-24 / 17) false))
      (Tree.witness (-45 / 64) true))
    (Tree.witness (-137 / 192) true))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLRL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (1 / 2), (17 / 32)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (1 / 2), (17 / 32)⟩ : Box) 0 cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 127) false)
              (Tree.split
                (Tree.witness (-19 / 64) true)
                (Tree.witness (192 / 127) false)))
            (Tree.witness (-29 / 96) true))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 45) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-24 / 17) false))
                (Tree.witness (-45 / 64) true)))
            (Tree.witness (-7 / 24) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (-137 / 192) true))))
            (Tree.witness (-29 / 96) true))))
      (Tree.split
        (Tree.witness (192 / 49) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.witness (-23 / 32) true))
            (Tree.witness (4) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-96 / 67) false)
              (Tree.witness (-23 / 32) true))
            (Tree.witness (96 / 25) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 64) false)
            (Tree.witness (-19 / 64) true))
          (Tree.witness (7 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (-67 / 96) true)))
              (Tree.split
                (Tree.witness (-29 / 96) true)
                (Tree.witness (-17 / 24) true))))
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (5 / 48) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.witness (-137 / 192) true)
            (Tree.witness (192 / 49) true)))
        (Tree.split
          (Tree.witness (-17 / 24) true)
          (Tree.split
            (Tree.witness (-35 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 25) true)
                  (Tree.witness (-137 / 192) true))
                (Tree.witness (-23 / 32) true))
              (Tree.witness (-23 / 32) true)))))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLRR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (17 / 32), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (17 / 32), (9 / 16)⟩ : Box) 0 cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (1 / 2), (17 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (17 / 32), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-31 / 32), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-31 / 32), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-23 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 67) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 96) true)
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.witness (192 / 49) true)))
            (Tree.witness (-137 / 192) true)))
        (Tree.witness (-67 / 96) true)))
    (Tree.split
      (Tree.witness (-23 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 45) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.split
                  (Tree.witness (-24 / 17) false)
                  (Tree.witness (-137 / 192) true)))
              (Tree.witness (-96 / 67) false))
            (Tree.witness (-137 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-137 / 192) true))
                  (Tree.witness (-137 / 192) true)))
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-29 / 96) true)
                    (Tree.witness (-137 / 192) true))
                  (Tree.witness (-137 / 192) true))))
            (Tree.witness (-23 / 32) true))
          (Tree.witness (-139 / 192) true)))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (23 / 32), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (23 / 32), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (23 / 32), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLLLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 49) true)
      (Tree.split
        (Tree.witness (-35 / 48) true)
        (Tree.witness (192 / 49) true)))
    (Tree.witness (-23 / 32) true))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLLR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLLRRLLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 32) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-29 / 96) true)
                        (Tree.witness (-17 / 24) true))
                      (Tree.witness (-137 / 192) true)))
                  (Tree.witness (7 / 64) false))
                (Tree.witness (-137 / 192) true))
              (Tree.witness (-23 / 32) true))
            (Tree.witness (-139 / 192) true)))
        (Tree.split
          (Tree.witness (-47 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.witness (-23 / 32) true))
            (Tree.witness (-23 / 32) true))))
      (Tree.witness (-139 / 192) true))
    (Tree.witness (-47 / 64) true))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLLR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLRLRLLLRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (3 / 2) false)
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 21) false)
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.witness (96 / 25) true)))
      (Tree.witness (-31 / 96) true)))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLRLLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLLLRRLRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 21) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-24 / 17) false)
                (Tree.witness (-61 / 192) true))
              (Tree.witness (-96 / 67) false)))
          (Tree.witness (96 / 25) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-17 / 24) true)))
                (Tree.witness (-61 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-45 / 64) true)))
                (Tree.witness (-61 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 67) false)
                  (Tree.witness (-137 / 192) true))
                (Tree.witness (-5 / 16) true))))
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.witness (96 / 25) true))))))
      (Tree.witness (192 / 127) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.witness (-96 / 67) false))
          (Tree.split
            (Tree.witness (32 / 21) false)
            (Tree.split
              (Tree.witness (3 / 2) false)
              (Tree.witness (-192 / 133) false))))
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.witness (-17 / 24) true))
                (Tree.witness (-5 / 16) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 45) false)
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-61 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 25) true)
                  (Tree.witness (-23 / 32) true))
                (Tree.witness (192 / 49) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.witness (-137 / 192) true))
                (Tree.witness (32 / 21) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.split
                  (Tree.witness (32 / 21) false)
                  (Tree.witness (-17 / 24) true)))
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.witness (-45 / 64) true)))))))
      (Tree.witness (-59 / 192) true)))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLRLLR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (23 / 32), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (23 / 32), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLLLRRLRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLRLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (23 / 32), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLRLLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLRLRTree : Tree :=
  (Tree.witness (96 / 25) true)

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLRLR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLLRRLRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLRL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLRLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-45 / 64) true))
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-61 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-67 / 96) true))
                (Tree.witness (-61 / 192) true))))
          (Tree.witness (192 / 49) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 64) false)
                (Tree.witness (-31 / 96) true))
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.witness (-5 / 16) true))
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.witness (-61 / 192) true))))
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.witness (-23 / 32) true))))
      (Tree.split
        (Tree.witness (-61 / 192) true)
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.witness (192 / 49) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (96 / 25) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.witness (192 / 49) true))
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.witness (64 / 17) true)))))
        (Tree.split
          (Tree.witness (5 / 48) false)
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.witness (-137 / 192) true))))
      (Tree.witness (-5 / 16) true)))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLRRLL : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLLLRRLRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.witness (-5 / 16) true))
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.witness (-5 / 16) true)))
            (Tree.witness (-67 / 96) true))
          (Tree.witness (-17 / 24) true))
        (Tree.witness (-137 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.witness (64 / 17) true))
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.witness (96 / 25) true)
            (Tree.witness (-17 / 24) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (-61 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-23 / 32) true))
                (Tree.witness (-61 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.witness (-23 / 32) true)
                (Tree.witness (-5 / 16) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.split
                (Tree.witness (-35 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 192) true)
                    (Tree.witness (-23 / 32) true))
                  (Tree.witness (-23 / 32) true))))
            (Tree.witness (-139 / 192) true)))
        (Tree.witness (-45 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 64) true)
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 127) false)
                  (Tree.witness (-137 / 192) true))
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-59 / 192) true)
                  (Tree.witness (-137 / 192) true))
                (Tree.witness (-31 / 96) true)))))
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.witness (-17 / 24) true)
                (Tree.witness (-31 / 96) true)))
            (Tree.split
              (Tree.witness (-45 / 64) true)
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.witness (-61 / 192) true))))))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLRRLR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (23 / 32), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (23 / 32), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 3 cover7LLRLRRRRLRRRLLLRLRLLLRRLRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLRRL : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 2 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (23 / 32), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 2 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (23 / 32), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLRRLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 49) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 48) true)
        (Tree.witness (192 / 49) true))
      (Tree.split
        (Tree.witness (-35 / 48) true)
        (Tree.witness (64 / 17) true))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLRRR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLLRRLRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLRR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLRRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 67) false)
                  (Tree.witness (-29 / 96) true))
                (Tree.witness (-7 / 24) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 21) false)
                    (Tree.witness (5 / 48) false))
                  (Tree.witness (192 / 49) true))
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-7 / 24) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 45) false)
                    (Tree.witness (-137 / 192) true))
                  (Tree.witness (3 / 2) false))
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.split
                    (Tree.witness (192 / 127) false)
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.witness (3 / 2) false)))))))
          (Tree.split
            (Tree.witness (5 / 48) false)
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 64) false)
                      (Tree.witness (-23 / 32) true))
                    (Tree.witness (-23 / 32) true)))
                (Tree.witness (5 / 48) false))))))
      (Tree.split
        (Tree.witness (19 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-55 / 192) true))
                (Tree.witness (5 / 48) false))))
          (Tree.witness (19 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-137 / 192) true)
        (Tree.split
          (Tree.witness (-64 / 45) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.split
                    (Tree.witness (-96 / 67) false)
                    (Tree.witness (-17 / 24) true)))
                (Tree.witness (5 / 48) false))
              (Tree.witness (-17 / 24) true))
            (Tree.witness (-23 / 32) true))))
      (Tree.split
        (Tree.witness (5 / 48) false)
        (Tree.split
          (Tree.witness (-64 / 45) false)
          (Tree.witness (5 / 48) false)))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRLLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLLRRRLLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (192 / 49) true))))
            (Tree.witness (192 / 47) true))
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 25) true)
              (Tree.witness (-35 / 48) true))
            (Tree.witness (-47 / 64) true))))
      (Tree.split
        (Tree.witness (-139 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.witness (5 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (3 / 2) false))
                (Tree.witness (7 / 64) false)))
            (Tree.witness (192 / 49) true))
          (Tree.witness (5 / 48) false))))
    (Tree.split
      (Tree.witness (-137 / 192) true)
      (Tree.split
        (Tree.witness (-143 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-96 / 67) false)
            (Tree.witness (-47 / 64) true))
          (Tree.witness (-71 / 96) true)))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRLLR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLLRRRLLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRLLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRLLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (5 / 48) false)
    (Tree.witness (-47 / 64) true))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRLR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) 1 cover7LLRLRRRRLRRRLLLRLRLLLRRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRL : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (-19 / 64) true)))))
        (Tree.witness (-31 / 96) true))
      (Tree.witness (-29 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.witness (-96 / 67) false)))
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-19 / 64) true)
                      (Tree.witness (-17 / 24) true))
                    (Tree.witness (-17 / 24) true))
                  (Tree.witness (-29 / 96) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (-23 / 32) true)))
                    (Tree.witness (7 / 64) false))
                  (Tree.witness (-59 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-137 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.witness (192 / 127) false))
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.witness (-23 / 32) true))))
                (Tree.split
                  (Tree.witness (-137 / 192) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.witness (-23 / 32) true))))))))
        (Tree.witness (-5 / 16) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-5 / 16) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-96 / 67) false)))
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.witness (-59 / 192) true))
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 133) false)
                  (Tree.witness (-29 / 96) true))
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-59 / 192) true))))))
        (Tree.witness (-61 / 192) true))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRRLL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLLRRRRLLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 49) true)
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 21) false)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 25) true)
              (Tree.split
                (Tree.witness (3 / 2) false)
                (Tree.witness (7 / 64) false)))
            (Tree.witness (192 / 49) true)))
        (Tree.witness (96 / 25) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 43) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (96 / 25) true)))
              (Tree.witness (-137 / 192) true))
            (Tree.witness (-139 / 192) true)))
        (Tree.witness (64 / 17) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 43) false)
              (Tree.witness (-192 / 133) false))
            (Tree.witness (64 / 43) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (192 / 127) false))
                (Tree.split
                  (Tree.witness (-137 / 192) true)
                  (Tree.witness (64 / 43) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.split
                    (Tree.witness (64 / 43) false)
                    (Tree.witness (-35 / 48) true)))
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-139 / 192) true))
                    (Tree.witness (-139 / 192) true)))))
            (Tree.witness (-137 / 192) true)))
        (Tree.witness (64 / 43) false))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRRLR : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLLRRRRLRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRRL : Exterior false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRRLL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRRLR)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-59 / 192) true)
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-29 / 96) true))
                (Tree.witness (5 / 48) false))))
          (Tree.witness (3 / 32) false))
        (Tree.witness (-61 / 192) true))
      (Tree.split
        (Tree.witness (3 / 32) false)
        (Tree.witness (-61 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-5 / 16) true))
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-5 / 16) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 16) true)
                      (Tree.witness (-137 / 192) true))
                    (Tree.witness (-23 / 32) true)))
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-19 / 64) true)))
              (Tree.witness (-23 / 32) true)))
          (Tree.witness (5 / 48) false))
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-31 / 96) true))
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (-31 / 96) true)))))))
      (Tree.split
        (Tree.witness (5 / 48) false)
        (Tree.witness (-59 / 192) true))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRRRL : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLLRRRRRLTree (by decide +kernel)

private def cover7LLRLRRRRLRRRLLLRLRLLLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.split
                (Tree.witness (192 / 49) true)
                (Tree.split
                  (Tree.witness (-47 / 64) true)
                  (Tree.witness (192 / 49) true))))
            (Tree.witness (-137 / 192) true))
          (Tree.witness (-23 / 32) true))
        (Tree.witness (96 / 25) true))
      (Tree.split
        (Tree.witness (5 / 48) false)
        (Tree.split
          (Tree.witness (192 / 127) false)
          (Tree.witness (5 / 48) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-35 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 25) true)
              (Tree.split
                (Tree.witness (64 / 17) true)
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (64 / 17) true))))
            (Tree.witness (192 / 49) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.split
                  (Tree.witness (-35 / 48) true)
                  (Tree.witness (64 / 17) true)))
              (Tree.witness (-139 / 192) true))
            (Tree.witness (-47 / 64) true))))
      (Tree.split
        (Tree.witness (-139 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 65) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (-59 / 192) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-59 / 192) true)
                      (Tree.witness (-35 / 48) true))
                    (Tree.witness (-35 / 48) true))
                  (Tree.witness (-5 / 16) true))))
            (Tree.witness (64 / 17) true))
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.witness (-139 / 192) true))
            (Tree.witness (-47 / 64) true))))))

private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRRRR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) :=
  check_sound false false false (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 2 cover7LLRLRRRRLRRRLLLRLRLLLRRRRRRTree (by decide +kernel)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRRR : Exterior false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-5 / 32), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 1 = (⟨(-3 / 32), (-1 / 16), (-5 / 32), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 1 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRRRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) 0 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (9 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (9 / 16), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 4 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLRR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-15 / 16), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-15 / 16), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 3 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRRR)


private theorem cover7LLRLRRRRLRRRLLLRLRLLLR : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (11 / 16), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (11 / 16), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) 2 (hl.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRL) (hr.symm ▸ cover7LLRLRRRRLRRRLLLRLRLLLRR)

public theorem cover7LLRLRRRRLRRRLLLRLRLLLR_checked : Exterior false false false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (-1), (-7 / 8), (1 / 2), (5 / 8)⟩ : Box) := cover7LLRLRRRRLRRRLLLRLRLLLR

end CFM.Six.PhaseCover
