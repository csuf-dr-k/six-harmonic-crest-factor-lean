module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover3RLRRRLLLLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.witness (11 / 16) false))
            (Tree.split
              (Tree.witness (-27 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (-13 / 16) true))
                (Tree.witness (-43 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 96) true)
              (Tree.witness (23 / 32) false))
            (Tree.witness (-77 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.witness (-161 / 192) true))
          (Tree.witness (-157 / 192) true)))
      (Tree.split
        (Tree.witness (-13 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-57 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-15 / 64) true)
                  (Tree.witness (-167 / 192) true))
                (Tree.witness (-47 / 192) true)))
            (Tree.witness (-43 / 48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.split
                (Tree.witness (-55 / 64) true)
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.witness (-43 / 48) true))))
            (Tree.witness (-29 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (131 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.witness (131 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (24 / 17) true)
                (Tree.witness (43 / 64) false))
              (Tree.witness (21 / 32) false)))
          (Tree.split
            (Tree.witness (23 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-157 / 192) true))
              (Tree.witness (131 / 192) false)))))
      (Tree.split
        (Tree.witness (-25 / 96) true)
        (Tree.split
          (Tree.witness (61 / 96) false)
          (Tree.split
            (Tree.witness (125 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 192) true)
                  (Tree.witness (-169 / 192) true))
                (Tree.witness (-49 / 192) true))
              (Tree.witness (59 / 96) false)))))))

private theorem cover3RLRRRLLLLLLLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover3RLRRRLLLLLLLLTree (by decide +kernel)

private def cover3RLRRRLLLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-37 / 192) true)
          (Tree.witness (-5 / 6) true))
        (Tree.witness (-167 / 192) true))
      (Tree.witness (-7 / 8) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (133 / 192) false)
            (Tree.witness (-41 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (67 / 96) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (131 / 192) false)
                      (Tree.witness (-19 / 96) true))
                    (Tree.witness (-155 / 192) true)))
                (Tree.witness (-11 / 48) true))
              (Tree.witness (127 / 192) false))
            (Tree.split
              (Tree.witness (-5 / 24) true)
              (Tree.split
                (Tree.witness (192 / 59) false)
                (Tree.witness (-47 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 137) true)
                    (Tree.witness (-13 / 16) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-161 / 192) true))
              (Tree.witness (192 / 139) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-169 / 192) true))
              (Tree.witness (4 / 3) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-53 / 64) true)
              (Tree.split
                (Tree.witness (192 / 55) false)
                (Tree.split
                  (Tree.witness (31 / 48) false)
                  (Tree.witness (96 / 71) true))))
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.split
                (Tree.witness (192 / 55) false)
                (Tree.split
                  (Tree.witness (-7 / 32) true)
                  (Tree.witness (-55 / 64) true)))))))
      (Tree.split
        (Tree.witness (-25 / 96) true)
        (Tree.split
          (Tree.witness (-15 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-43 / 48) true)
              (Tree.witness (121 / 192) false))
            (Tree.witness (-23 / 96) true))))))

private theorem cover3RLRRRLLLLLLLR : Exterior true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover3RLRRRLLLLLLLRTree (by decide +kernel)


private theorem cover3RLRRRLLLLLLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover3RLRRRLLLLLLLL) (hr.symm ▸ cover3RLRRRLLLLLLLR)

private def cover3RLRRRLLLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-161 / 192) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (11 / 16) false)
                  (Tree.witness (-161 / 192) true))))
            (Tree.witness (-53 / 64) true))
          (Tree.witness (-79 / 96) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 192) true)
                  (Tree.witness (-41 / 48) true))
                (Tree.witness (-25 / 96) true)))
            (Tree.witness (-167 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-57 / 64) true)
              (Tree.split
                (Tree.witness (-41 / 48) true)
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.witness (-57 / 64) true))))
            (Tree.witness (-43 / 48) true)))
        (Tree.witness (-169 / 192) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (139 / 192) false)
          (Tree.split
            (Tree.witness (45 / 64) false)
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.witness (131 / 192) false))))
        (Tree.witness (11 / 96) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 96) true)
          (Tree.split
            (Tree.witness (127 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 96) true)
                  (Tree.witness (-7 / 8) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (121 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (3 / 32) false)
              (Tree.witness (5 / 64) false))
            (Tree.split
              (Tree.witness (-7 / 8) true)
              (Tree.witness (31 / 48) false)))
          (Tree.split
            (Tree.witness (13 / 192) false)
            (Tree.split
              (Tree.witness (-173 / 192) true)
              (Tree.split
                (Tree.witness (-27 / 32) true)
                (Tree.witness (127 / 192) false))))))))

private theorem cover3RLRRRLLLLLLRL : Exterior true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover3RLRRRLLLLLLRLTree (by decide +kernel)

private def cover3RLRRRLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-41 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (11 / 16) false)
                      (Tree.witness (-13 / 64) true))
                    (Tree.witness (-13 / 16) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.witness (-11 / 48) true)
                  (Tree.witness (-55 / 64) true)))
              (Tree.witness (67 / 96) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 64) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-163 / 192) true))
              (Tree.split
                (Tree.witness (192 / 59) false)
                (Tree.witness (-43 / 192) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 6) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (133 / 192) false)
                  (Tree.witness (-155 / 192) true))
                (Tree.witness (11 / 16) false)))
            (Tree.split
              (Tree.witness (-163 / 192) true)
              (Tree.split
                (Tree.witness (192 / 61) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 96) true)
                    (Tree.witness (-27 / 32) true))
                  (Tree.witness (-55 / 64) true))))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 48) true)
              (Tree.split
                (Tree.witness (-151 / 192) true)
                (Tree.witness (-157 / 192) true)))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-41 / 48) true))))
          (Tree.witness (-161 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-85 / 96) true)
              (Tree.witness (31 / 48) false))
            (Tree.witness (-15 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-175 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (41 / 64) false)
                  (Tree.witness (-57 / 64) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-43 / 48) true))
          (Tree.witness (-57 / 64) true)))))

private theorem cover3RLRRRLLLLLLRR : Exterior true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 3 cover3RLRRRLLLLLLRRTree (by decide +kernel)


private theorem cover3RLRRRLLLLLLR : Exterior true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 4), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (1 / 4), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover3RLRRRLLLLLLRL) (hr.symm ▸ cover3RLRRRLLLLLLRR)


private theorem cover3RLRRRLLLLLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover3RLRRRLLLLLLL) (hr.symm ▸ cover3RLRRRLLLLLLR)

private def cover3RLRRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-27 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (192 / 139) true))
              (Tree.witness (5 / 48) false))
            (Tree.witness (19 / 192) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (17 / 192) false)
                    (Tree.witness (127 / 192) false))
                  (Tree.witness (121 / 192) false))
                (Tree.split
                  (Tree.witness (-57 / 64) true)
                  (Tree.witness (121 / 192) false)))
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.split
                  (Tree.witness (-29 / 32) true)
                  (Tree.split
                    (Tree.witness (17 / 192) false)
                    (Tree.witness (41 / 64) false)))))
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (-167 / 192) true))
              (Tree.witness (7 / 96) false)))))
      (Tree.split
        (Tree.witness (-29 / 32) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 143) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (64 / 19) false)))
              (Tree.witness (-157 / 192) true))
            (Tree.witness (-27 / 32) true))
          (Tree.witness (-167 / 192) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (-167 / 192) true)
        (Tree.witness (17 / 192) false))
      (Tree.witness (-163 / 192) true)))

private theorem cover3RLRRRLLLLLR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 1 cover3RLRRRLLLLLRTree (by decide +kernel)


private theorem cover3RLRRRLLLLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3RLRRRLLLLLL) (hr.symm ▸ cover3RLRRRLLLLLR)

private def cover3RLRRRLLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-173 / 192) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-89 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-15 / 16) true))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.split
                (Tree.witness (-187 / 192) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-4) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-47 / 48) true)
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 192) true)
          (Tree.witness (-187 / 192) true))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-1) true)))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover3RLRRRLLLLRLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover3RLRRRLLLLRLLTree (by decide +kernel)

private def cover3RLRRRLLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-47 / 192) true)
              (Tree.witness (-23 / 96) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 48) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-175 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-179 / 192) true)
                (Tree.split
                  (Tree.witness (-85 / 96) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-91 / 96) true))
            (Tree.witness (-59 / 64) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-48 / 29) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 47) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-61 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-91 / 96) true))
                  (Tree.witness (-7 / 24) true)))
              (Tree.witness (-47 / 48) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 64) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-179 / 192) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-181 / 192) true)
        (Tree.split
          (Tree.witness (-96 / 55) false)
          (Tree.witness (-1) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-179 / 192) true)))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover3RLRRRLLLLRLR : Exterior true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover3RLRRRLLLLRLRTree (by decide +kernel)


private theorem cover3RLRRRLLLLRL : Exterior true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLRRRLLLLRLL) (hr.symm ▸ cover3RLRRRLLLLRLR)

private def cover3RLRRRLLLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-59 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 32) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-185 / 192) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-61 / 64) true))))
          (Tree.witness (-1) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-187 / 192) true)
            (Tree.split
              (Tree.witness (-89 / 96) true)
              (Tree.witness (-192 / 43) true)))
          (Tree.witness (-1) true)))
      (Tree.witness (-63 / 64) true)))

private theorem cover3RLRRRLLLLRRLLL : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (1 / 2), (1)⟩ : Box) 4 cover3RLRRRLLLLRRLLLTree (by decide +kernel)

private def cover3RLRRRLLLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1 / 4) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-179 / 192) true))))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-15 / 16) true)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (13 / 192) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-91 / 96) true)
          (Tree.witness (59 / 96) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-175 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 96) true)
                  (Tree.witness (-31 / 32) true))
                (Tree.split
                  (Tree.witness (11 / 192) false)
                  (Tree.witness (-187 / 192) true)))
              (Tree.witness (-61 / 64) true)))
          (Tree.split
            (Tree.witness (1 / 16) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (11 / 192) false))))
        (Tree.witness (-89 / 96) true))
      (Tree.split
        (Tree.witness (13 / 192) false)
        (Tree.witness (-181 / 192) true))))

private theorem cover3RLRRRLLLLRRLLRL : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4)⟩ : Box) 0 cover3RLRRRLLLLRRLLRLTree (by decide +kernel)

private def cover3RLRRRLLLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-185 / 192) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-191 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-1) true)))))
          (Tree.witness (-55 / 192) true))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-191 / 192) true))
            (Tree.witness (-9 / 32) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-63 / 64) true))
                (Tree.witness (-181 / 192) true))
              (Tree.witness (-31 / 32) true))
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-31 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (7 / 192) false))
            (Tree.witness (-5 / 16) true)))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.witness (-31 / 32) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-1) true)))))))

private theorem cover3RLRRRLLLLRRLLRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (3 / 4), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (3 / 4), (1)⟩ : Box) 0 cover3RLRRRLLLLRRLLRRTree (by decide +kernel)


private theorem cover3RLRRRLLLLRRLLR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) 4 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLRRRLLLLRRLLRL) (hr.symm ▸ cover3RLRRRLLLLRRLLRR)


private theorem cover3RLRRRLLLLRRLL : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLRRRLLLLRRLLL) (hr.symm ▸ cover3RLRRRLLLLRRLLR)

private def cover3RLRRRLLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1) true)
    (Tree.split
      (Tree.witness (-15 / 16) true)
      (Tree.witness (-47 / 48) true)))

private theorem cover3RLRRRLLLLRRLR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 3 cover3RLRRRLLLLRRLRTree (by decide +kernel)


private theorem cover3RLRRRLLLLRRL : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 4), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (1 / 4), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLRRRLLLLRRLL) (hr.symm ▸ cover3RLRRRLLLLRRLR)

private def cover3RLRRRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-181 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 192) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-89 / 96) true)))
                (Tree.witness (3 / 64) false))
              (Tree.split
                (Tree.witness (-23 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-179 / 192) true))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (1 / 24) false)
              (Tree.witness (-179 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (1 / 24) false)
              (Tree.witness (-23 / 24) true))
            (Tree.witness (3 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-47 / 48) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 96) false)
                  (Tree.witness (-7 / 24) true))
                (Tree.witness (-31 / 96) true))
              (Tree.split
                (Tree.witness (-191 / 192) true)
                (Tree.witness (-9 / 32) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-185 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-7 / 24) true)
                      (Tree.witness (-31 / 32) true))
                    (Tree.witness (-95 / 96) true)))
                (Tree.witness (5 / 192) false))
              (Tree.witness (-63 / 64) true))
            (Tree.split
              (Tree.witness (1 / 32) false)
              (Tree.witness (-1) true))))))
    (Tree.witness (-185 / 192) true))

private theorem cover3RLRRRLLLLRRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 2 cover3RLRRRLLLLRRRTree (by decide +kernel)


private theorem cover3RLRRRLLLLRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLRRRLLLLRRL) (hr.symm ▸ cover3RLRRRLLLLRRR)


private theorem cover3RLRRRLLLLR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLRRRLLLLRL) (hr.symm ▸ cover3RLRRRLLLLRR)


private theorem cover3RLRRRLLLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLRRRLLLLL) (hr.symm ▸ cover3RLRRRLLLLR)

private def cover3RLRRRLLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (31 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 48) false)
            (Tree.witness (192 / 143) true))
          (Tree.witness (39 / 64) false))
        (Tree.witness (5 / 8) false)))
    (Tree.split
      (Tree.witness (67 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 48) false)
                (Tree.witness (64 / 21) false))
              (Tree.split
                (Tree.witness (43 / 64) false)
                (Tree.witness (192 / 65) false)))
            (Tree.witness (192 / 65) false))
          (Tree.split
            (Tree.witness (5 / 8) false)
            (Tree.split
              (Tree.split
                (Tree.witness (119 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1 / 4) true)
                      (Tree.split
                        (Tree.witness (5 / 8) false)
                        (Tree.witness (-169 / 192) true)))
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (115 / 192) false)))
              (Tree.split
                (Tree.witness (125 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 64) true)
                    (Tree.witness (-85 / 96) true))
                  (Tree.witness (61 / 96) false))))))
        (Tree.split
          (Tree.witness (96 / 31) false)
          (Tree.witness (115 / 192) false)))))

private theorem cover3RLRRRLLLRLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover3RLRRRLLLRLLTree (by decide +kernel)

private def cover3RLRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 67) true)
          (Tree.split
            (Tree.witness (119 / 192) false)
            (Tree.split
              (Tree.witness (121 / 192) false)
              (Tree.split
                (Tree.witness (3 / 64) false)
                (Tree.witness (96 / 71) true)))))
        (Tree.witness (64 / 47) true))
      (Tree.witness (32 / 25) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 139) true)
              (Tree.witness (19 / 192) false))
            (Tree.witness (3 / 32) false))
          (Tree.split
            (Tree.split
              (Tree.witness (125 / 192) false)
              (Tree.witness (11 / 192) false))
            (Tree.witness (11 / 192) false)))
        (Tree.split
          (Tree.witness (192 / 65) false)
          (Tree.split
            (Tree.witness (59 / 96) false)
            (Tree.split
              (Tree.witness (5 / 8) false)
              (Tree.witness (3 / 64) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 29) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (3 / 32) false)
                    (Tree.split
                      (Tree.witness (39 / 64) false)
                      (Tree.witness (-11 / 12) true)))
                  (Tree.witness (5 / 8) false))
                (Tree.split
                  (Tree.witness (-43 / 48) true)
                  (Tree.witness (32 / 25) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-43 / 48) true)
                  (Tree.split
                    (Tree.witness (5 / 64) false)
                    (Tree.witness (121 / 192) false)))
                (Tree.witness (-7 / 8) true)))
            (Tree.split
              (Tree.witness (64 / 51) true)
              (Tree.witness (-57 / 64) true))))
        (Tree.witness (64 / 51) true))))

private theorem cover3RLRRRLLLRLR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover3RLRRRLLLRLRTree (by decide +kernel)


private theorem cover3RLRRRLLLRL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3RLRRRLLLRLL) (hr.symm ▸ cover3RLRRRLLLRLR)

private def cover3RLRRRLLLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-19 / 64) true)
    (Tree.split
      (Tree.witness (-29 / 96) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (-59 / 192) true))))

private theorem cover3RLRRRLLLRRL : Exterior true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 cover3RLRRRLLLRRLTree (by decide +kernel)

private def cover3RLRRRLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (119 / 192) false)
        (Tree.witness (-7 / 24) true))
      (Tree.witness (55 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 48) true)
          (Tree.split
            (Tree.witness (96 / 77) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-91 / 96) true)
                (Tree.witness (37 / 64) false))
              (Tree.witness (-181 / 192) true))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-53 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-95 / 96) true)
                (Tree.witness (-29 / 96) true))
              (Tree.witness (-1) true)))))
      (Tree.witness (107 / 192) false)))

private theorem cover3RLRRRLLLRRRL : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover3RLRRRLLLRRRLTree (by decide +kernel)

private def cover3RLRRRLLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (39 / 64) false)
            (Tree.witness (1 / 24) false))
          (Tree.witness (7 / 192) false))
        (Tree.split
          (Tree.witness (-31 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (5 / 96) false)
                  (Tree.witness (-61 / 192) true))
                (Tree.witness (-59 / 192) true)))
            (Tree.witness (1 / 48) false))))
      (Tree.witness (59 / 96) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (59 / 96) false)
              (Tree.split
                (Tree.witness (-185 / 192) true)
                (Tree.witness (7 / 12) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-15 / 16) true)
                (Tree.witness (29 / 48) false))
              (Tree.witness (-89 / 96) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-185 / 192) true)
                (Tree.split
                  (Tree.witness (32 / 25) true)
                  (Tree.witness (115 / 192) false)))
              (Tree.witness (-185 / 192) true))
            (Tree.witness (-15 / 16) true)))
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.witness (37 / 64) false))
              (Tree.witness (-1) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-1) true)
                (Tree.split
                  (Tree.witness (-185 / 192) true)
                  (Tree.split
                    (Tree.witness (-1 / 3) true)
                    (Tree.witness (-1) true))))
              (Tree.witness (-1) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (37 / 64) false)
          (Tree.split
            (Tree.witness (19 / 32) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 192) false)
                (Tree.witness (37 / 64) false))
              (Tree.witness (32 / 27) true))))
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.witness (35 / 64) false)
            (Tree.split
              (Tree.witness (55 / 96) false)
              (Tree.split
                (Tree.witness (-47 / 48) true)
                (Tree.witness (35 / 64) false))))))))

private theorem cover3RLRRRLLLRRRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover3RLRRRLLLRRRRTree (by decide +kernel)


private theorem cover3RLRRRLLLRRR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1), (-3 / 4), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-3 / 4), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLRRRLLLRRRL) (hr.symm ▸ cover3RLRRRLLLRRRR)


private theorem cover3RLRRRLLLRR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLRRRLLLRRL) (hr.symm ▸ cover3RLRRRLLLRRR)


private theorem cover3RLRRRLLLR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLRRRLLLRL) (hr.symm ▸ cover3RLRRRLLLRR)


private theorem cover3RLRRRLLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLRRRLLLL) (hr.symm ▸ cover3RLRRRLLLR)

private def cover3RLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-3 / 16) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-5 / 24) true)
                      (Tree.split
                        (Tree.witness (64 / 19) false)
                        (Tree.witness (-23 / 96) true)))
                    (Tree.witness (-43 / 192) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-43 / 192) true)))
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-1 / 4) true)))
          (Tree.witness (-7 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-169 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 192) true)
                      (Tree.split
                        (Tree.witness (16 / 5) false)
                        (Tree.witness (-1 / 4) true)))
                    (Tree.witness (-11 / 48) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 48) true)
                      (Tree.split
                        (Tree.witness (96 / 31) false)
                        (Tree.split
                          (Tree.witness (-47 / 192) true)
                          (Tree.witness (-7 / 8) true))))
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1 / 4) true)))))
                (Tree.witness (11 / 96) false))
              (Tree.split
                (Tree.witness (-1 / 4) true)
                (Tree.witness (-11 / 12) true))))
          (Tree.split
            (Tree.witness (-37 / 192) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-49 / 192) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-181 / 192) true)
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (-61 / 64) true)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-63 / 64) true))))
        (Tree.split
          (Tree.witness (-169 / 192) true)
          (Tree.witness (19 / 192) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-1 / 4) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-191 / 192) true)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (-1 / 4) true)))
      (Tree.witness (-1) true)))

private theorem cover3RLRRRLLRL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover3RLRRRLLRLTree (by decide +kernel)

private def cover3RLRRRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (32 / 11) false)
          (Tree.witness (-49 / 192) true))
        (Tree.split
          (Tree.witness (192 / 61) false)
          (Tree.witness (7 / 12) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (8 / 3) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (3) false)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 65) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-47 / 192) true)
                  (Tree.split
                    (Tree.witness (64 / 21) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-85 / 96) true)
                  (Tree.split
                    (Tree.witness (3) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (96 / 35) false))))
                (Tree.split
                  (Tree.witness (-47 / 192) true)
                  (Tree.witness (192 / 71) false))))))
        (Tree.split
          (Tree.witness (96 / 31) false)
          (Tree.split
            (Tree.witness (39 / 64) false)
            (Tree.witness (48 / 17) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 67) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (8 / 3) false))))

private theorem cover3RLRRRLLRRLL : Exterior true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover3RLRRRLLRRLLTree (by decide +kernel)

private def cover3RLRRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 29) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 51) true)
              (Tree.split
                (Tree.witness (192 / 155) true)
                (Tree.split
                  (Tree.witness (-11 / 12) true)
                  (Tree.witness (192 / 67) false))))
            (Tree.witness (64 / 51) true)))
        (Tree.witness (32 / 11) false))
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 31) false)
          (Tree.split
            (Tree.witness (-49 / 192) true)
            (Tree.split
              (Tree.witness (192 / 157) true)
              (Tree.witness (192 / 71) false))))
        (Tree.witness (64 / 23) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (16 / 5) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-89 / 96) true)
                  (Tree.witness (192 / 65) false))
                (Tree.split
                  (Tree.witness (-181 / 192) true)
                  (Tree.witness (32 / 11) false)))
              (Tree.witness (-173 / 192) true))
            (Tree.witness (-59 / 64) true)))
        (Tree.witness (192 / 65) false))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 64) true)
                  (Tree.witness (48 / 17) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (5 / 64) false))
            (Tree.witness (-181 / 192) true)))
        (Tree.witness (192 / 67) false))))

private theorem cover3RLRRRLLRRLR : Exterior true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true false false (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 1 cover3RLRRRLLRRLRTree (by decide +kernel)


private theorem cover3RLRRRLLRRL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover3RLRRRLLRRLL) (hr.symm ▸ cover3RLRRRLLRRLR)

private def cover3RLRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-191 / 192) true))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.witness (192 / 157) true)
            (Tree.witness (-29 / 96) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (64 / 55) true)
            (Tree.witness (-1638027 / 6250000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-179 / 192) true)
            (Tree.witness (-1) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 55) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 71) false)
                      (Tree.witness (-59 / 192) true))
                    (Tree.witness (109 / 192) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 23) false)
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (192 / 73) false))))
              (Tree.witness (192 / 167) true))
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.split
                (Tree.witness (96 / 85) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1) true)
                    (Tree.witness (55 / 96) false))
                  (Tree.witness (-1) true))))))
        (Tree.split
          (Tree.witness (-1) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 73) false))
            (Tree.witness (-5 / 16) true))))))

private theorem cover3RLRRRLLRRR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 cover3RLRRRLLRRRTree (by decide +kernel)


private theorem cover3RLRRRLLRR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover3RLRRRLLRRL) (hr.symm ▸ cover3RLRRRLLRRR)


private theorem cover3RLRRRLLR : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLRRRLLRL) (hr.symm ▸ cover3RLRRRLLRR)


private theorem cover3RLRRRLL : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLRRRLLL) (hr.symm ▸ cover3RLRRRLLR)

public theorem cover3RLRRRLL_checked : Exterior true false false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover3RLRRRLL
private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-59 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.split
                          (Tree.witness (-59 / 96) true)
                          (Tree.witness (-1638027 / 6250000) true))))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 41) true)
                      (Tree.witness (-39 / 64) true))
                    (Tree.witness (-39 / 64) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 41) true)
                        (Tree.witness (5 / 32) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-39 / 64) true)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))))
                    (Tree.witness (192 / 41) true))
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
                      (Tree.witness (-59 / 96) true)))))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (192 / 41) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (5 / 32) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLLRTree : Tree :=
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
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (-59 / 96) true))
                            (Tree.witness (-59 / 96) true)))
                        (Tree.split
                          (Tree.witness (-60607241 / 100000000) true)
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (-39 / 64) true))))
                      (Tree.witness (-59 / 96) true))
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-59 / 96) true))))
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
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-48 / 37) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-39 / 64) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (5 / 32) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true))
        (Tree.witness (-59 / 96) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (192 / 41) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-60607241 / 100000000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true))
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
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (192 / 41) true))
            (Tree.split
              (Tree.witness (-17 / 64) true)
              (Tree.witness (192 / 41) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.witness (-39 / 64) true))))
          (Tree.witness (-1638027 / 6250000) true)))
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
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-59 / 96) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true))
                (Tree.witness (-39 / 64) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-39 / 64) true))
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.witness (192 / 41) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLLL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-39 / 64) true))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-59 / 96) true)))
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (-17 / 64) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 41) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-59 / 96) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLLR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) 0 = (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) 0 = (⟨(-179 / 1024), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLRTree : Tree :=
  (Tree.witness (-17 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (139 / 512), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (139 / 512), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-48 / 37) false)
                    (Tree.witness (-59 / 96) true))
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-59 / 96) true)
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
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.witness (5 / 32) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true)))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-48 / 37) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-48 / 37) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-383 / 1024), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-383 / 1024), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (192 / 41) true))))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-59 / 96) true))
          (Tree.witness (-59 / 96) true)))
      (Tree.witness (192 / 41) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (5 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 41) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (192 / 41) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-39 / 64) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (5 / 32) false)
            (Tree.witness (-59 / 96) true))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLRL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (267 / 512), (535 / 1024), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (267 / 512), (535 / 1024), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-59 / 96) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-39 / 64) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (192 / 41) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (192 / 41) true)
            (Tree.witness (-60607241 / 100000000) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 37) false)
        (Tree.witness (-59 / 96) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-59 / 96) true)))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-48 / 37) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-59 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLRR : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (535 / 1024), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (535 / 1024), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLR : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 2 = (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (267 / 512), (535 / 1024), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 2 = (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (535 / 1024), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLL : Exterior false true false (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 1 = (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-383 / 1024), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 1 = (⟨(-45 / 256), (-179 / 1024), (-383 / 1024), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-59 / 96) true)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
          (Tree.witness (-17 / 64) true))
        (Tree.split
          (Tree.witness (-39 / 64) true)
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 96) true)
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
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (192 / 41) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.witness (-39 / 64) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.witness (-59 / 96) true))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLR : Exterior false true false (⟨(-179 / 1024), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-179 / 1024), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 0 = (⟨(-45 / 256), (-179 / 1024), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 0 = (⟨(-179 / 1024), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (139 / 512), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (139 / 512), (35 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (139 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (139 / 512), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (305 / 512), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (305 / 512), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.witness (-59 / 96) true))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (192 / 41) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.witness (-59 / 96) true)))))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (192 / 41) true)))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.witness (192 / 41) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 41) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-17 / 64) true)
                        (Tree.witness (-60607241 / 100000000) true))
                      (Tree.witness (-59 / 96) true)))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLR : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRL : Exterior false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-45 / 256), (-89 / 512), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (192 / 41) true)))))
        (Tree.witness (5 / 32) false))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRLL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRLRTree : Tree :=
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
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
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
                (Tree.witness (-59 / 96) true)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.witness (-39 / 64) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-59 / 96) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 64) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-17 / 64) true))))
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
                (Tree.witness (-1638027 / 6250000) true))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRLR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRL : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (133 / 256), (267 / 512), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (267 / 512), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRRTree : Tree :=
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
              (Tree.witness (192 / 41) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-17 / 64) true))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 41) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-59 / 96) true))
            (Tree.witness (-59 / 96) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRR : Exterior false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-191 / 512), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 = (⟨(-89 / 512), (-11 / 64), (-191 / 512), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLR : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-45 / 256), (-89 / 512), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 = (⟨(-89 / 512), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRL : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := by
  have hl : left (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (69 / 256)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 = (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (69 / 256), (35 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRLR)

public theorem cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRL_checked : Exterior false true false (⟨(-45 / 256), (-11 / 64), (-3 / 8), (-95 / 256), (133 / 256), (67 / 128), (19 / 32), (153 / 256), (17 / 64), (35 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLLLRLLRLLLLRLLLRLRRLLLLRLRL
private def cover7LLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-11 / 48) true)
            (Tree.split
              (Tree.witness (-43 / 192) true)
              (Tree.witness (57 / 64) false)))
          (Tree.witness (-43 / 192) true))
        (Tree.witness (-1 / 4) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (192) true))
              (Tree.witness (-61 / 192) true)))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (167 / 192) false))

private theorem cover7LLRRLLL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover7LLRRLLLTree (by decide +kernel)

private def cover7LLRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (179 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-15 / 64) true))
              (Tree.witness (57 / 64) false))
            (Tree.witness (175 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (167 / 192) false)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (83 / 96) false)))
          (Tree.witness (13 / 96) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.witness (15 / 16) false))
            (Tree.witness (-48) true))
          (Tree.split
            (Tree.split
              (Tree.witness (96) true)
              (Tree.witness (-21 / 64) true))
            (Tree.split
              (Tree.witness (-192 / 5) true)
              (Tree.witness (173 / 192) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.split
                  (Tree.witness (192) true)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (55 / 64) false))
                    (Tree.witness (-21 / 64) true))
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96) true)
                  (Tree.witness (-15 / 64) true))
                (Tree.witness (48) true))
              (Tree.split
                (Tree.witness (79 / 96) false)
                (Tree.split
                  (Tree.witness (161 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (77 / 96) false))
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (19 / 24) false)))))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (192 / 7) true))
              (Tree.split
                (Tree.witness (157 / 192) false)
                (Tree.split
                  (Tree.witness (161 / 192) false)
                  (Tree.witness (-19 / 64) true))))))))
    (Tree.witness (55 / 64) false))

private theorem cover7LLRRLLR : Exterior false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 2 cover7LLRRLLRTree (by decide +kernel)


private theorem cover7LLRRLL : Exterior false false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1), (-1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover7LLRRLLL) (hr.symm ▸ cover7LLRRLLR)

private def cover7LLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (169 / 192) false)
            (Tree.witness (35 / 192) false))
          (Tree.witness (31 / 192) false))
        (Tree.witness (-21 / 64) true)))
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
                    (Tree.witness (187 / 192) false)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (43 / 48) false)))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (64) true)
                (Tree.split
                  (Tree.witness (29 / 32) false)
                  (Tree.witness (-65 / 192) true))))
            (Tree.split
              (Tree.witness (-11 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192) true)
                      (Tree.witness (-85 / 192) true))
                    (Tree.witness (31 / 192) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-43 / 96) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-43 / 96) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (64 / 5) true))
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.witness (-21 / 64) true))))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (59 / 64) false)
          (Tree.split
            (Tree.witness (55 / 64) false)
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-27 / 64) true)
              (Tree.witness (167 / 192) false))
            (Tree.witness (-15 / 32) true))
          (Tree.split
            (Tree.witness (13 / 16) false)
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.witness (-67 / 192) true)
                (Tree.witness (77 / 96) false))))))))

private theorem cover7LLRRLR : Exterior false false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound false false false (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 1 cover7LLRRLRTree (by decide +kernel)


private theorem cover7LLRRL : Exterior false false false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1), (-1 / 2), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 = (⟨(-1 / 2), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) 0 (hl.symm ▸ cover7LLRRLL) (hr.symm ▸ cover7LLRRLR)

private def cover7LLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-49 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.split
                  (Tree.witness (-43 / 192) true)
                  (Tree.witness (85 / 96) false)))
              (Tree.witness (1 / 12) false))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (3 / 4) false)))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (13 / 192) false))))

private theorem cover7LLRRR : Exterior false false false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound false false false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 cover7LLRRRTree (by decide +kernel)


private theorem cover7LLRR : Exterior false false false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 = (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) 4 (hl.symm ▸ cover7LLRRL) (hr.symm ▸ cover7LLRRR)

public theorem cover7LLRR_checked : Exterior false false false (⟨(-1), (0), (-1), (0), (0), (1), (0), (1), (-1), (1)⟩ : Box) := cover7LLRR

end CFM.Six.PhaseCover
