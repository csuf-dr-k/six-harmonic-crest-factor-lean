module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3RLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-53 / 96) true)
                (Tree.witness (31 / 192) false))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-33 / 64) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-49 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 16) true)
            (Tree.witness (-25 / 48) true))
          (Tree.witness (-53 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (51 / 64) false)
              (Tree.witness (-5 / 12) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-23 / 48) true))))
        (Tree.witness (25 / 192) false))))

private theorem cover3RLLRLLLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover3RLLRLLLLTree (by decide +kernel)

private def cover3RLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-113 / 192) true)
              (Tree.witness (11 / 64) false))
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.witness (155 / 192) false)
                (Tree.witness (-55 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.witness (41 / 192) false))
            (Tree.witness (32 / 7) false)))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.witness (25000000 / 5300587) false)
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (77 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (17 / 96) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 32) false)
                (Tree.witness (192 / 47) false))
              (Tree.witness (49 / 64) false))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (155 / 192) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (71 / 96) false)
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (32 / 7) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover3RLLRLLLRL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover3RLLRLLLRLTree (by decide +kernel)

private def cover3RLLRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 96) true)
          (Tree.witness (192 / 47) false))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-113 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (49 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 13) false)
              (Tree.witness (67 / 96) false))
            (Tree.witness (47 / 64) false)))
        (Tree.split
          (Tree.witness (19 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (3 / 4) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (139 / 192) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (67 / 96) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 61) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (32 / 21) true)
              (Tree.split
                (Tree.witness (35 / 48) false)
                (Tree.witness (5 / 48) false))))
          (Tree.witness (192 / 127) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (5 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 65) true)
                  (Tree.witness (7 / 64) false))
                (Tree.witness (19 / 192) false)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (137 / 192) false)
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (192 / 55) false))))))))

private theorem cover3RLLRLLLRR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover3RLLRLLLRRTree (by decide +kernel)


private theorem cover3RLLRLLLR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLLLRL) (hr.symm ▸ cover3RLLRLLLRR)


private theorem cover3RLLRLLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLLLL) (hr.symm ▸ cover3RLLRLLLR)

private def cover3RLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-9 / 16) true)
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-19 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-101 / 192) true)))
            (Tree.split
              (Tree.witness (3 / 64) false)
              (Tree.witness (13 / 16) false)))
          (Tree.witness (3 / 64) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.split
                (Tree.witness (-35 / 48) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (3 / 4) false)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (-133 / 192) true))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (51 / 64) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (47 / 64) false))
                (Tree.witness (-61 / 96) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 12) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-17 / 24) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover3RLLRLLR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 cover3RLLRLLRTree (by decide +kernel)


private theorem cover3RLLRLL : Exterior true false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLLL) (hr.symm ▸ cover3RLLRLLR)

private def cover3RLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 55) false)
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (-13 / 24) true)))
            (Tree.witness (4) false))
          (Tree.witness (5 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 43) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 43) false)))))
        (Tree.split
          (Tree.witness (48 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 43) false)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.split
                    (Tree.witness (192 / 47) false)
                    (Tree.witness (5 / 64) false)))
                (Tree.witness (4) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-107 / 192) true)
                    (Tree.witness (1 / 24) false)))
                (Tree.witness (64 / 17) false)))
            (Tree.witness (48 / 13) false)))))
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 48) false)
                (Tree.witness (-7 / 12) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (1 / 48) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-71 / 96) true))
            (Tree.split
              (Tree.witness (7 / 64) false)
              (Tree.witness (-139 / 192) true))))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (-17 / 24) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 192) false)
                (Tree.witness (64 / 17) false))
              (Tree.split
                (Tree.witness (1 / 48) false)
                (Tree.witness (-71 / 96) true))))))))

private theorem cover3RLLRLR : Exterior true false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 cover3RLLRLRTree (by decide +kernel)


private theorem cover3RLLRL : Exterior true false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLL) (hr.symm ▸ cover3RLLRLR)

private def cover3RLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 96) false)
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.witness (5 / 96) false))

private theorem cover3RLLRRLLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover3RLLRRLLLTree (by decide +kernel)

private def cover3RLLRRLLRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (13 / 192) false)))
      (Tree.witness (1 / 12) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (47 / 64) false)
            (Tree.split
              (Tree.witness (5 / 48) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-13 / 64) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (23 / 192) false))))
          (Tree.witness (11 / 96) false))
        (Tree.split
          (Tree.witness (-7 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 192) false)
                  (Tree.witness (-47 / 192) true))
                (Tree.witness (-1 / 4) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 192) true)
                      (Tree.witness (-163 / 192) true))
                    (Tree.witness (-83 / 96) true))
                  (Tree.split
                    (Tree.witness (-23 / 96) true)
                    (Tree.witness (-167 / 192) true)))
                (Tree.split
                  (Tree.witness (5 / 48) false)
                  (Tree.witness (-25 / 96) true))))
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-41 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-15 / 64) true)
                      (Tree.witness (-167 / 192) true))
                    (Tree.witness (-85 / 96) true)))
                (Tree.witness (19 / 192) false))))))
      (Tree.witness (45 / 64) false)))

private theorem cover3RLLRRLLRLLLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover3RLLRRLLRLLLLTree (by decide +kernel)

private def cover3RLLRRLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 12) false)
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 192) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-41 / 192) true)
                    (Tree.witness (-41 / 48) true))
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.split
                      (Tree.witness (-47 / 192) true)
                      (Tree.witness (-83 / 96) true))))
                (Tree.witness (-15 / 64) true)))
            (Tree.split
              (Tree.witness (5 / 64) false)
              (Tree.split
                (Tree.witness (-27 / 32) true)
                (Tree.split
                  (Tree.witness (1 / 12) false)
                  (Tree.witness (-1 / 4) true)))))
          (Tree.witness (5 / 48) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (67 / 96) false)
          (Tree.witness (1 / 12) false))
        (Tree.split
          (Tree.witness (65 / 96) false)
          (Tree.witness (1 / 16) false)))))

private theorem cover3RLLRRLLRLLLR : Exterior true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 cover3RLLRRLLRLLLRTree (by decide +kernel)


private theorem cover3RLLRRLLRLLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3RLLRRLLRLLLL) (hr.symm ▸ cover3RLLRRLLRLLLR)

private def cover3RLLRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.split
                  (Tree.witness (-85 / 96) true)
                  (Tree.witness (5 / 64) false)))
              (Tree.witness (17 / 192) false))
            (Tree.witness (1 / 12) false)))
        (Tree.witness (1 / 12) false)))
    (Tree.witness (1 / 12) false))

private theorem cover3RLLRRLLRLLR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover3RLLRRLLRLLRTree (by decide +kernel)


private theorem cover3RLLRRLLRLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3RLLRRLLRLLL) (hr.symm ▸ cover3RLLRRLLRLLR)

private def cover3RLLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-25 / 96) true)
                      (Tree.witness (-169 / 192) true))
                    (Tree.witness (-96 / 25) true))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true)))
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
                  (Tree.witness (-96 / 61) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 96) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-83 / 96) true)
                    (Tree.witness (-4) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (1 / 16) false)
                (Tree.split
                  (Tree.witness (-43 / 48) true)
                  (Tree.witness (5 / 64) false)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-192 / 43) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-4) true)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover3RLLRRLLRLRL : Exterior true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 cover3RLLRRLLRLRLTree (by decide +kernel)

private def cover3RLLRRLLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (5 / 96) false)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (3 / 64) false)))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover3RLLRRLLRLRRLL : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 cover3RLLRRLLRLRRLLTree (by decide +kernel)

private def cover3RLLRRLLRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 12) false)
              (Tree.witness (-192 / 53) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.witness (-96 / 25) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (5 / 64) false))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.split
            (Tree.witness (-29 / 32) true)
            (Tree.split
              (Tree.witness (13 / 192) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (13 / 192) false))))))
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 192) false)
          (Tree.split
            (Tree.witness (-181 / 192) true)
            (Tree.split
              (Tree.witness (1 / 16) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 96) false)
                    (Tree.witness (-91 / 96) true))
                  (Tree.witness (1 / 16) false))
                (Tree.witness (1 / 16) false)))))
        (Tree.split
          (Tree.witness (3 / 64) false)
          (Tree.split
            (Tree.witness (-91 / 96) true)
            (Tree.witness (5 / 96) false)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-48 / 13) true)
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 53) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (-64 / 17) true)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 47) true)
          (Tree.split
            (Tree.witness (-59 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-181 / 192) true))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-91 / 96) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 96) false)
                    (Tree.witness (-187 / 192) true))
                  (Tree.split
                    (Tree.witness (1 / 24) false)
                    (Tree.witness (-187 / 192) true))))
              (Tree.witness (-192 / 47) true))))
        (Tree.split
          (Tree.witness (-192 / 47) true)
          (Tree.split
            (Tree.witness (-91 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-23 / 24) true))
                  (Tree.witness (5 / 96) false))
                (Tree.witness (5 / 96) false))
              (Tree.witness (-192 / 47) true)))))))

private theorem cover3RLLRRLLRLRRLRL : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) 4 cover3RLLRRLLRLRRLRLTree (by decide +kernel)

private def cover3RLLRRLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (3 / 64) false))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.witness (7 / 192) false))))

private theorem cover3RLLRRLLRLRRLRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) 4 cover3RLLRRLLRLRRLRRTree (by decide +kernel)


private theorem cover3RLLRRLLRLRRLR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRRLLRLRRLRL) (hr.symm ▸ cover3RLLRRLLRLRRLRR)


private theorem cover3RLLRRLLRLRRL : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (-1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 4), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRRLLRLRRLL) (hr.symm ▸ cover3RLLRRLLRLRRLR)

private def cover3RLLRRLLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (1 / 32) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (5 / 96) false)
              (Tree.split
                (Tree.witness (-89 / 96) true)
                (Tree.witness (11 / 192) false)))
            (Tree.witness (13 / 192) false))
          (Tree.witness (1 / 16) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 13) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-96 / 25) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (5 / 96) false))
                  (Tree.witness (-29 / 96) true))))
            (Tree.split
              (Tree.witness (3 / 64) false)
              (Tree.split
                (Tree.witness (-15 / 16) true)
                (Tree.witness (11 / 192) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 24) false)
              (Tree.split
                (Tree.witness (-31 / 32) true)
                (Tree.witness (3 / 64) false)))
            (Tree.split
              (Tree.witness (1 / 48) false)
              (Tree.witness (-91 / 96) true)))))
      (Tree.witness (3 / 64) false)))

private theorem cover3RLLRRLLRLRRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover3RLLRRLLRLRRRTree (by decide +kernel)


private theorem cover3RLLRRLLRLRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLRRLLRLRRL) (hr.symm ▸ cover3RLLRRLLRLRRR)


private theorem cover3RLLRRLLRLR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLRRLLRLRL) (hr.symm ▸ cover3RLLRRLLRLRR)


private theorem cover3RLLRRLLRL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLLRRLLRLL) (hr.symm ▸ cover3RLLRRLLRLR)

private def cover3RLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (17 / 24) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.witness (137 / 192) false)
              (Tree.witness (11 / 192) false))
            (Tree.witness (43 / 64) false)))
        (Tree.split
          (Tree.witness (5 / 192) false)
          (Tree.split
            (Tree.witness (1 / 16) false)
            (Tree.split
              (Tree.witness (137 / 192) false)
              (Tree.witness (1 / 32) false))))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 24) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-61 / 192) true)))
        (Tree.witness (1 / 64) false))))

private theorem cover3RLLRRLLRR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover3RLLRRLLRRTree (by decide +kernel)


private theorem cover3RLLRRLLR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRRLLRL) (hr.symm ▸ cover3RLLRRLLRR)


private theorem cover3RLLRRLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRRLLL) (hr.symm ▸ cover3RLLRRLLR)

private def cover3RLLRRLRLTree : Tree :=
  (Tree.witness (3 / 64) false)

private theorem cover3RLLRRLRL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover3RLLRRLRLTree (by decide +kernel)

private def cover3RLLRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (13 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 192) false)
                  (Tree.split
                    (Tree.witness (-169 / 192) true)
                    (Tree.witness (7 / 96) false)))
                (Tree.witness (3 / 32) false))
              (Tree.witness (13 / 192) false)))
          (Tree.witness (1 / 12) false)))
      (Tree.split
        (Tree.witness (1 / 16) false)
        (Tree.split
          (Tree.witness (-163 / 192) true)
          (Tree.witness (1 / 12) false))))
    (Tree.witness (7 / 96) false))

private theorem cover3RLLRRLRRLL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 cover3RLLRRLRRLLTree (by decide +kernel)

private def cover3RLLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (1 / 24) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (1 / 48) false)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 41) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-64 / 39) false))
                (Tree.split
                  (Tree.witness (13 / 192) false)
                  (Tree.witness (-64 / 41) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.split
                    (Tree.witness (-179 / 192) true)
                    (Tree.witness (3 / 64) false)))
                (Tree.witness (13 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-64 / 39) false))
                (Tree.witness (-64 / 39) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-96 / 23) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-173 / 192) true)
                    (Tree.split
                      (Tree.witness (1 / 16) false)
                      (Tree.witness (-5 / 16) true))))
                (Tree.split
                  (Tree.witness (7 / 192) false)
                  (Tree.witness (-173 / 192) true)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (1 / 24) false))
              (Tree.witness (1 / 32) false))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (1 / 32) false)))))
      (Tree.split
        (Tree.witness (5 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 121) false)
              (Tree.witness (-89 / 96) true))
            (Tree.witness (-192 / 113) false))
          (Tree.witness (7 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (3 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 192) false)
                  (Tree.witness (-89 / 96) true))
                (Tree.witness (3 / 64) false))
              (Tree.witness (7 / 192) false)))
          (Tree.witness (1 / 64) false)))
      (Tree.witness (5 / 192) false)))

private theorem cover3RLLRRLRRLR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 cover3RLLRRLRRLRTree (by decide +kernel)


private theorem cover3RLLRRLRRL : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLLRRLRRLL) (hr.symm ▸ cover3RLLRRLRRLR)

private def cover3RLLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 24) false)
          (Tree.witness (133 / 192) false))
        (Tree.split
          (Tree.witness (5 / 192) false)
          (Tree.witness (133 / 192) false)))
      (Tree.witness (3 / 64) false))
    (Tree.witness (1 / 32) false))

private theorem cover3RLLRRLRRR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover3RLLRRLRRRTree (by decide +kernel)


private theorem cover3RLLRRLRR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRRLRRL) (hr.symm ▸ cover3RLLRRLRRR)


private theorem cover3RLLRRLR : Exterior true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRRLRL) (hr.symm ▸ cover3RLLRRLRR)


private theorem cover3RLLRRL : Exterior true false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLRRLL) (hr.symm ▸ cover3RLLRRLR)

private def cover3RLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 24) false)
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 12) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 32) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (3 / 64) false)
                          (Tree.witness (-15 / 16) true))
                        (Tree.witness (13 / 192) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (1 / 24) false)
                          (Tree.witness (-23 / 24) true))
                        (Tree.witness (11 / 192) false)))
                    (Tree.witness (-96 / 23) true))
                  (Tree.witness (1 / 24) false)))
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (3 / 64) false)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (5 / 192) false)
                          (Tree.witness (-187 / 192) true))
                        (Tree.witness (1 / 24) false))
                      (Tree.witness (1 / 16) false)))
                  (Tree.witness (1 / 64) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 48) false)
                (Tree.split
                  (Tree.witness (192 / 31) false)
                  (Tree.witness (5 / 192) false)))
              (Tree.split
                (Tree.witness (1 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-89 / 96) true)
                    (Tree.witness (-4) true))
                  (Tree.witness (1 / 192) false))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 192) false)
                (Tree.split
                  (Tree.witness (1 / 16) false)
                  (Tree.split
                    (Tree.witness (24 / 17) true)
                    (Tree.witness (1 / 32) false))))
              (Tree.witness (3 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 48) false)
                (Tree.split
                  (Tree.witness (11 / 192) false)
                  (Tree.split
                    (Tree.witness (96 / 25) false)
                    (Tree.witness (1 / 64) false))))
              (Tree.witness (1 / 32) false)))
          (Tree.witness (1 / 96) false))))
    (Tree.witness (11 / 192) false))

private theorem cover3RLLRRR : Exterior true false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 cover3RLLRRRTree (by decide +kernel)


private theorem cover3RLLRR : Exterior true false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLRRL) (hr.symm ▸ cover3RLLRRR)


private theorem cover3RLLR : Exterior true false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLLRL) (hr.symm ▸ cover3RLLRR)

public theorem cover3RLLR_checked : Exterior true false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover3RLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRLTree : Tree :=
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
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
                          (Tree.witness (-1638027 / 6250000) true))))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRL : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRLTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRL_checked : Exterior false true false (⟨(-23 / 128), (-45 / 256), (-99 / 256), (-49 / 128), (65 / 128), (131 / 256), (37 / 64), (75 / 128), (1 / 4), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLLLRL
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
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
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true)))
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
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (265 / 1024), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLLLTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLLRTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))))))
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
                    (Tree.witness (-192 / 149) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-192 / 149) false)))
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
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 149) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLLR : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLL : Exterior false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-787 / 2048), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 = (⟨(-183 / 1024), (-365 / 2048), (-787 / 2048), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLRTree : Tree :=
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-39 / 64) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLR : Exterior false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-183 / 1024), (-365 / 2048), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 0 = (⟨(-365 / 2048), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (265 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (265 / 1024), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-192 / 149) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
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
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.witness (-192 / 149) false)))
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
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLRRTree : Tree :=
  (Tree.split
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 149) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (593 / 1024), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (593 / 1024), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (527 / 1024), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (527 / 1024), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRL_checked : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-197 / 512), (-393 / 1024), (263 / 512), (33 / 64), (37 / 64), (297 / 512), (33 / 128), (133 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLRLRLRLRLRRLLLRRLLRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (29 / 192) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLRLTree : Tree :=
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
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (29 / 192) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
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
                      (Tree.witness (-64 / 49) false)))
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-64 / 49) false)
                            (Tree.witness (-119 / 192) true))
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (29 / 192) false)
                          (Tree.witness (-1638027 / 6250000) true))))))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-1638027 / 6250000) true)))))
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
                      (Tree.witness (29 / 192) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (7 / 48) false))))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))))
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
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.witness (-121 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 37) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-17 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-5 / 8) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (29 / 192) false))
                      (Tree.witness (-119 / 192) true))
                    (Tree.witness (-119 / 192) true))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-13 / 48) true))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-13 / 48) true)
                    (Tree.witness (-5 / 8) true))))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-119 / 192) true)))))))))
    (Tree.split
      (Tree.witness (29 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 37) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-64 / 49) false))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (-64 / 49) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (69 / 128), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (69 / 128), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-47 / 128), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-47 / 128), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (7 / 48) false)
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
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (29 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-5 / 8) true)))
                      (Tree.witness (-119 / 192) true)))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-5 / 8) true)))
            (Tree.witness (7 / 48) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLRTree : Tree :=
  (Tree.witness (-13 / 48) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-48 / 37) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-5 / 8) true))))
          (Tree.witness (29 / 192) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-5 / 8) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRLL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-48 / 37) false))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-48 / 37) false))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.witness (-64 / 49) false)))
    (Tree.split
      (Tree.witness (-13 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-13 / 48) true)
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-1638027 / 6250000) true)))
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true)))))
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-119 / 192) true)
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
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-64 / 49) false))))
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (7 / 48) false))
                  (Tree.witness (-5 / 8) true))))
            (Tree.witness (-1638027 / 6250000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 37) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-9 / 32) true))
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.witness (-53 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.witness (29 / 192) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.witness (-48 / 37) false)))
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
                    (Tree.witness (-64 / 49) false)))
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
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (41 / 64), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (35 / 64), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (35 / 64), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRL_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-3 / 8), (-23 / 64), (17 / 32), (9 / 16), (5 / 8), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRL
private def cover5RRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 13) false)
          (Tree.witness (-17 / 32) true))
        (Tree.witness (-192 / 53) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 53) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.witness (3 / 32) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-32 / 9) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (16) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 5) true)
                (Tree.witness (-4) false))
              (Tree.witness (64 / 7) true)))
          (Tree.split
            (Tree.witness (19 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 32) true)
                  (Tree.split
                    (Tree.witness (-96 / 23) false)
                    (Tree.witness (-109 / 192) true)))
                (Tree.split
                  (Tree.witness (-107 / 192) true)
                  (Tree.split
                    (Tree.witness (-192 / 49) false)
                    (Tree.witness (-19 / 32) true))))
              (Tree.witness (17 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 55) false)
              (Tree.split
                (Tree.witness (192 / 17) true)
                (Tree.witness (-48 / 11) false)))
            (Tree.witness (-96 / 23) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-192 / 49) false)
                    (Tree.witness (27 / 32) false))
                  (Tree.witness (27 / 32) false))
                (Tree.witness (-96 / 23) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (13 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (5 / 64) false)
                      (Tree.witness (-48 / 11) false))
                    (Tree.witness (17 / 192) false)))
                (Tree.witness (1 / 16) false)))
            (Tree.split
              (Tree.witness (-192 / 47) false)
              (Tree.split
                (Tree.witness (96 / 11) true)
                (Tree.split
                  (Tree.witness (1 / 12) false)
                  (Tree.witness (-64 / 15) false)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-4) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (17 / 192) false))
        (Tree.split
          (Tree.witness (-64 / 15) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 47) false)
              (Tree.witness (1 / 24) false))
            (Tree.witness (-192 / 41) false))))))

private theorem cover5RRRLLLLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover5RRRLLLLLLTree (by decide +kernel)

private def cover5RRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-115 / 192) true)
        (Tree.witness (-192 / 47) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (-192 / 49) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 5) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (64 / 7) true)
                (Tree.split
                  (Tree.witness (-29 / 64) true)
                  (Tree.split
                    (Tree.witness (-32 / 7) false)
                    (Tree.witness (-53 / 96) true)))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-64 / 13) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-24 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (19 / 192) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (-32 / 7) false))))

private theorem cover5RRRLLLLLR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover5RRRLLLLLRTree (by decide +kernel)


private theorem cover5RRRLLLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5RRRLLLLLL) (hr.symm ▸ cover5RRRLLLLLR)

private def cover5RRRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-109 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (1 / 32) false))
            (Tree.witness (-41 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (1 / 48) false))
            (Tree.witness (-115 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 48) false)
              (Tree.split
                (Tree.witness (49 / 64) false)
                (Tree.witness (7 / 192) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.witness (13 / 16) false))
                (Tree.witness (-109 / 192) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (1 / 16) false)
                      (Tree.split
                        (Tree.witness (-55 / 96) true)
                        (Tree.witness (5 / 96) false)))
                    (Tree.witness (149 / 192) false))
                  (Tree.witness (37 / 48) false))
                (Tree.split
                  (Tree.witness (5 / 96) false)
                  (Tree.split
                    (Tree.witness (-64 / 13) false)
                    (Tree.witness (25 / 32) false))))))
          (Tree.split
            (Tree.witness (151 / 192) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (51 / 64) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.split
            (Tree.witness (1 / 96) false)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 24) false)
                  (Tree.witness (163 / 192) false))
                (Tree.witness (3 / 64) false))
              (Tree.witness (1 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.witness (-24 / 5) false))
              (Tree.witness (3 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (1 / 192) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (51 / 64) false))
                (Tree.witness (1 / 192) false))))))))

private theorem cover5RRRLLLLRL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover5RRRLLLLRLTree (by decide +kernel)

private def cover5RRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-19 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.split
                    (Tree.witness (-192 / 41) false)
                    (Tree.witness (-53 / 96) true)))
                (Tree.split
                  (Tree.witness (-19 / 32) true)
                  (Tree.witness (-24 / 5) false))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-16 / 3) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5RRRLLLLRR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover5RRRLLLLRRTree (by decide +kernel)


private theorem cover5RRRLLLLR : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5RRRLLLLRL) (hr.symm ▸ cover5RRRLLLLRR)


private theorem cover5RRRLLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(0), (1 / 2), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5RRRLLLLL) (hr.symm ▸ cover5RRRLLLLR)

private def cover5RRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 19) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 17) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (41 / 48) false)
                  (Tree.split
                    (Tree.witness (49 / 64) false)
                    (Tree.witness (-64 / 15) false)))
                (Tree.witness (-96 / 23) false)))
            (Tree.witness (-192 / 47) false))
          (Tree.witness (-64 / 15) false)))
      (Tree.witness (-48 / 11) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (181 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 53) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-64 / 17) false)))
        (Tree.split
          (Tree.witness (79 / 96) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (27 / 32) false)
                  (Tree.witness (1 / 16) false))
                (Tree.witness (-32 / 7) false))
              (Tree.split
                (Tree.witness (151 / 192) false)
                (Tree.split
                  (Tree.witness (163 / 192) false)
                  (Tree.witness (19 / 24) false))))
            (Tree.split
              (Tree.witness (-192 / 43) false)
              (Tree.witness (149 / 192) false)))))
      (Tree.split
        (Tree.witness (-55 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 5) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (19 / 24) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (-24 / 5) false))
          (Tree.witness (-24 / 5) false)))))

private theorem cover5RRRLLLR : Exterior false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 cover5RRRLLLRTree (by decide +kernel)


private theorem cover5RRRLLL : Exterior false true false (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(0), (1 / 2), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5RRRLLLL) (hr.symm ▸ cover5RRRLLLR)

private def cover5RRRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-48 / 13) false)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-96 / 25) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-109 / 192) true)
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.split
                    (Tree.witness (-192 / 131) true)
                    (Tree.witness (-113 / 192) true))))
              (Tree.witness (5 / 96) false))
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.split
                (Tree.witness (-19 / 32) true)
                (Tree.split
                  (Tree.witness (-113 / 192) true)
                  (Tree.witness (-192 / 47) false))))))
        (Tree.witness (-192 / 49) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 17) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-3 / 2) true)))
            (Tree.witness (-32 / 21) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 125) true)
              (Tree.witness (7 / 192) false))
            (Tree.witness (-192 / 113) true)))
        (Tree.split
          (Tree.witness (-192 / 133) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-24 / 17) true)
              (Tree.split
                (Tree.witness (-64 / 15) false)
                (Tree.witness (-3 / 2) true)))
            (Tree.witness (-32 / 21) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (5 / 48) false)
        (Tree.split
          (Tree.witness (-64 / 13) false)
          (Tree.split
            (Tree.witness (11 / 192) false)
            (Tree.witness (-192 / 37) false))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-64 / 15) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (1 / 32) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 47) false)
              (Tree.witness (1 / 24) false))
            (Tree.witness (-192 / 41) false))
          (Tree.split
            (Tree.witness (3 / 64) false)
            (Tree.split
              (Tree.witness (-192 / 41) false)
              (Tree.witness (5 / 192) false)))))))

private theorem cover5RRRLLRLLL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 cover5RRRLLRLLLTree (by decide +kernel)

private def cover5RRRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-64 / 15) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-192 / 47) false))
      (Tree.witness (-192 / 113) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 19) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-48 / 11) false)))
              (Tree.witness (3 / 64) false))
            (Tree.witness (-192 / 35) false)))
        (Tree.witness (-192 / 41) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 7) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-32 / 7) false))
                (Tree.split
                  (Tree.witness (7 / 96) false)
                  (Tree.witness (-24 / 5) false))))
            (Tree.witness (-16 / 3) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (3 / 32) false)
                  (Tree.witness (-32 / 7) false))
                (Tree.witness (-64 / 37) true))
              (Tree.witness (1 / 32) false))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-192 / 31) false))))
        (Tree.witness (-64 / 13) false))))

private theorem cover5RRRLLRLLR : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover5RRRLLRLLRTree (by decide +kernel)


private theorem cover5RRRLLRLL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5RRRLLRLLL) (hr.symm ▸ cover5RRRLLRLLR)

private def cover5RRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 47) false))
              (Tree.split
                (Tree.witness (5 / 192) false)
                (Tree.split
                  (Tree.witness (-192 / 49) false)
                  (Tree.witness (-7 / 12) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 192) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-37 / 64) true)
                (Tree.witness (-16 / 11) true))
              (Tree.witness (-64 / 43) true))
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.split
                  (Tree.witness (-96 / 61) true)
                  (Tree.split
                    (Tree.witness (1 / 48) false)
                    (Tree.witness (-113 / 192) true))))
              (Tree.split
                (Tree.witness (1 / 192) false)
                (Tree.witness (-192 / 121) true))))
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-192 / 121) true))
              (Tree.witness (-192 / 119) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-115 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (0) false)))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5RRRLLRLRLL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover5RRRLLRLRLLTree (by decide +kernel)

private def cover5RRRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (1 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-115 / 192) true)
                (Tree.witness (-64 / 15) false))
              (Tree.split
                (Tree.witness (1 / 48) false)
                (Tree.witness (-192 / 43) false)))
            (Tree.witness (1 / 192) false)))
        (Tree.split
          (Tree.witness (1 / 192) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.witness (-1 / 64) false)))))
    (Tree.split
      (Tree.witness (-1 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 96) false)
                (Tree.witness (-24 / 5) false))
              (Tree.split
                (Tree.witness (1 / 192) false)
                (Tree.split
                  (Tree.witness (-32 / 7) false)
                  (Tree.split
                    (Tree.witness (-1 / 192) false)
                    (Tree.witness (-192 / 41) false)))))
            (Tree.witness (-1 / 64) false)))
        (Tree.split
          (Tree.witness (-1 / 64) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (0) false))
            (Tree.witness (-1 / 24) false))))))

private theorem cover5RRRLLRLRLR : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover5RRRLLRLRLRTree (by decide +kernel)


private theorem cover5RRRLLRLRL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover5RRRLLRLRLL) (hr.symm ▸ cover5RRRLLRLRLR)

private def cover5RRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-60607241 / 100000000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (1 / 96) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (-192 / 35) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1 / 96) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-192 / 113) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 96) false)
                  (Tree.witness (-96 / 19) false))
                (Tree.split
                  (Tree.witness (1 / 192) false)
                  (Tree.witness (-16 / 3) false))))
            (Tree.witness (-192 / 35) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (1 / 48) false)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (0) false)))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5RRRLLRLRR : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) 4 cover5RRRLLRLRRTree (by decide +kernel)


private theorem cover5RRRLLRLR : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (-1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1 / 2), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover5RRRLLRLRL) (hr.symm ▸ cover5RRRLLRLRR)


private theorem cover5RRRLLRL : Exterior false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (0), (1 / 2), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5RRRLLRLL) (hr.symm ▸ cover5RRRLLRLR)

private def cover5RRRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-48 / 13) false)
      (Tree.witness (-192 / 37) false))
    (Tree.witness (-192 / 43) false))

private theorem cover5RRRLLRRL : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) 3 cover5RRRLLRRLTree (by decide +kernel)

private def cover5RRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 49) false)
            (Tree.split
              (Tree.witness (59 / 64) false)
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (-192 / 47) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 125) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-3 / 2) true)
                (Tree.witness (175 / 192) false))
              (Tree.split
                (Tree.witness (-113 / 192) true)
                (Tree.split
                  (Tree.witness (-7 / 12) true)
                  (Tree.witness (-64 / 41) true)))))
          (Tree.witness (-64 / 43) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 7) false)
                (Tree.witness (1 / 48) false))
              (Tree.witness (-64 / 13) false))
            (Tree.split
              (Tree.witness (53 / 64) false)
              (Tree.split
                (Tree.witness (-24 / 5) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 192) false)
                    (Tree.witness (151 / 192) false))
                  (Tree.split
                    (Tree.witness (-1 / 96) false)
                    (Tree.witness (-16 / 3) false))))))
          (Tree.split
            (Tree.witness (-24 / 5) false)
            (Tree.split
              (Tree.witness (25 / 32) false)
              (Tree.witness (-64 / 13) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 192) false)
                    (Tree.witness (-192 / 43) false))
                  (Tree.split
                    (Tree.witness (7 / 192) false)
                    (Tree.witness (-192 / 41) false)))
                (Tree.witness (1 / 192) false))
              (Tree.witness (-96 / 17) false))
            (Tree.split
              (Tree.split
                (Tree.witness (83 / 96) false)
                (Tree.witness (-1 / 64) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-192 / 41) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-192 / 41) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 19) false)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.witness (-5 / 192) false))
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-64 / 13) false)))
                (Tree.witness (1 / 192) false))))
          (Tree.split
            (Tree.witness (-192 / 35) false)
            (Tree.split
              (Tree.witness (77 / 96) false)
              (Tree.witness (-192 / 35) false))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-32 / 7) false)
        (Tree.witness (-192 / 113) true))
      (Tree.witness (-96 / 17) false)))

private theorem cover5RRRLLRRR : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) :=
  check_sound false true false (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) 3 cover5RRRLLRRRTree (by decide +kernel)


private theorem cover5RRRLLRR : Exterior false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1 / 2), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 = (⟨(1 / 2), (1), (1 / 2), (1), (1 / 2), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover5RRRLLRRL) (hr.symm ▸ cover5RRRLLRRR)


private theorem cover5RRRLLR : Exterior false true false (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (0), (1 / 2), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 = (⟨(1 / 2), (1), (1 / 2), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover5RRRLLRL) (hr.symm ▸ cover5RRRLLRR)


private theorem cover5RRRLL : Exterior false true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(0), (1 / 2), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 = (⟨(1 / 2), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover5RRRLLL) (hr.symm ▸ cover5RRRLLR)

public theorem cover5RRRLL_checked : Exterior false true false (⟨(0), (1), (0), (1), (0), (1), (-1), (0), (-1), (0)⟩ : Box) := cover5RRRLL

end CFM.Six.PhaseCover
