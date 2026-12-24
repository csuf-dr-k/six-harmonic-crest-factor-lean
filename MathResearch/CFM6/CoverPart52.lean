module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover2RLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) false)
            (Tree.witness (-192 / 25) true))
          (Tree.witness (25000000 / 5300587) false))
        (Tree.witness (25000000 / 5300587) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-91 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 19) true)
                (Tree.witness (-15 / 32) true)))
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.witness (-192 / 19) true)))
          (Tree.witness (192 / 47) false))
        (Tree.witness (48 / 11) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (65 / 192) false)
            (Tree.witness (-48 / 5) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) false)
              (Tree.witness (5 / 16) false))
            (Tree.split
              (Tree.witness (-64 / 7) true)
              (Tree.split
                (Tree.witness (9 / 32) false)
                (Tree.split
                  (Tree.witness (-64 / 7) true)
                  (Tree.witness (25000000 / 5300587) false))))))
        (Tree.split
          (Tree.witness (7 / 24) false)
          (Tree.witness (48 / 11) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 48) false)
            (Tree.split
              (Tree.witness (-192 / 17) true)
              (Tree.witness (17 / 48) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) false)
                (Tree.split
                  (Tree.witness (3 / 8) false)
                  (Tree.witness (25000000 / 5300587) false)))
              (Tree.witness (11 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 17) true)
                (Tree.split
                  (Tree.witness (-7 / 16) true)
                  (Tree.witness (-192 / 13) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (35 / 96) false)
                    (Tree.split
                      (Tree.witness (17 / 48) false)
                      (Tree.split
                        (Tree.witness (-48 / 5) true)
                        (Tree.split
                          (Tree.witness (-48 / 5) true)
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) true)
                            (Tree.witness (65 / 192) false))))))
                  (Tree.witness (1 / 3) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-85 / 192) true)
                    (Tree.split
                      (Tree.witness (17 / 48) false)
                      (Tree.witness (-7 / 16) true)))
                  (Tree.witness (11 / 32) false))))))
        (Tree.witness (64 / 17) false))))

private theorem cover2RLRRRLL : Exterior true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover2RLRRRLLTree (by decide +kernel)

private def cover2RLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 11) true)
        (Tree.split
          (Tree.witness (-192 / 23) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-48 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-192 / 19) true))
            (Tree.witness (-96 / 11) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 25) true)
                (Tree.split
                  (Tree.witness (-192 / 23) true)
                  (Tree.witness (64 / 15) false)))
              (Tree.witness (-48 / 5) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 7) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-109 / 192) true))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) false)
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-115 / 192) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-23 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-49 / 96) true)
            (Tree.witness (-32 / 3) true))
          (Tree.split
            (Tree.witness (-103 / 192) true)
            (Tree.split
              (Tree.witness (-48 / 5) true)
              (Tree.witness (-33 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (4) false)
          (Tree.witness (-113 / 192) true))
        (Tree.split
          (Tree.witness (48 / 11) false)
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover2RLRRRLRL : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover2RLRRRLRLTree (by decide +kernel)

private def cover2RLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-48 / 5) true)
        (Tree.split
          (Tree.witness (-192 / 19) true)
          (Tree.split
            (Tree.witness (-48 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 91) false)
                (Tree.witness (-12) true))
              (Tree.witness (-50000000 / 18699419) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-12) true)
            (Tree.split
              (Tree.witness (7 / 32) false)
              (Tree.witness (-192 / 17) true)))
          (Tree.witness (-16) true))
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) false)
            (Tree.split
              (Tree.witness (19 / 96) false)
              (Tree.witness (-16) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 7) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 32) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.witness (41 / 192) false)
                    (Tree.witness (-60607241 / 100000000) true))))
              (Tree.witness (-64 / 5) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 64) false)
                  (Tree.split
                    (Tree.witness (41 / 192) false)
                    (Tree.split
                      (Tree.witness (-192 / 11) true)
                      (Tree.witness (43 / 192) false))))
                (Tree.witness (19 / 96) false))
              (Tree.witness (-192 / 13) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 17) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 17) true)
            (Tree.split
              (Tree.witness (-32 / 3) true)
              (Tree.split
                (Tree.witness (-43 / 96) true)
                (Tree.witness (-64 / 5) true))))
          (Tree.split
            (Tree.witness (-64 / 5) true)
            (Tree.witness (-50000000 / 18699419) false))))
      (Tree.witness (-96 / 5) true)))

private theorem cover2RLRRRLRR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 cover2RLRRRLRRTree (by decide +kernel)


private theorem cover2RLRRRLR : Exterior true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RLRRRLRL) (hr.symm ▸ cover2RLRRRLRR)


private theorem cover2RLRRRL : Exterior true false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RLRRRLL) (hr.symm ▸ cover2RLRRRLR)

private def cover2RLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (25000000 / 5300587) false)
    (Tree.split
      (Tree.witness (25000000 / 5300587) false)
      (Tree.witness (192 / 53) false)))

private theorem cover2RLRRRRL : Exterior true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 cover2RLRRRRLTree (by decide +kernel)

private def cover2RLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) false)
          (Tree.split
            (Tree.witness (25000000 / 5300587) false)
            (Tree.witness (-96 / 11) true)))
        (Tree.witness (25000000 / 5300587) false))
      (Tree.witness (192 / 41) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-33 / 64) true)
                  (Tree.witness (25000000 / 5300587) false))
                (Tree.witness (25000000 / 5300587) false))
              (Tree.witness (-13 / 24) true))
            (Tree.split
              (Tree.witness (-192 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 64) true)
                  (Tree.split
                    (Tree.witness (-15 / 32) true)
                    (Tree.split
                      (Tree.witness (-97 / 192) true)
                      (Tree.split
                        (Tree.witness (-48 / 5) true)
                        (Tree.witness (-47 / 96) true)))))
                (Tree.witness (-103 / 192) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) false)
          (Tree.split
            (Tree.witness (192 / 41) false)
            (Tree.split
              (Tree.witness (-192 / 19) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-64 / 7) true)
                    (Tree.split
                      (Tree.witness (64 / 15) false)
                      (Tree.split
                        (Tree.witness (-48 / 5) true)
                        (Tree.split
                          (Tree.witness (-192 / 169) true)
                          (Tree.witness (-1 / 2) true)))))
                  (Tree.witness (48 / 11) false))
                (Tree.witness (25000000 / 5300587) false))))))
      (Tree.witness (64 / 15) false)))

private theorem cover2RLRRRRRL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover2RLRRRRRLTree (by decide +kernel)

private def cover2RLRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 25) true)
              (Tree.split
                (Tree.witness (53 / 192) false)
                (Tree.witness (25000000 / 5300587) false)))
            (Tree.witness (-48 / 5) true)))
        (Tree.split
          (Tree.witness (-192 / 19) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-32 / 3) true)
                  (Tree.witness (-1) true))
                (Tree.split
                  (Tree.witness (-32 / 3) true)
                  (Tree.witness (-1) true))))
            (Tree.witness (-32 / 3) true))))
      (Tree.split
        (Tree.witness (25000000 / 5300587) false)
        (Tree.split
          (Tree.witness (-48 / 5) true)
          (Tree.split
            (Tree.witness (-64 / 63) true)
            (Tree.witness (-48 / 43) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (192 / 43) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) false)
                  (Tree.split
                    (Tree.witness (-96 / 7) true)
                    (Tree.split
                      (Tree.witness (-31 / 32) true)
                      (Tree.witness (-192 / 17) true))))
                (Tree.witness (25000000 / 5300587) false))
              (Tree.witness (4) false))
            (Tree.witness (-96 / 7) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (43 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-63 / 64) true)
                      (Tree.witness (-12) true))
                    (Tree.witness (1 / 4) false)))
                (Tree.split
                  (Tree.witness (1 / 4) false)
                  (Tree.witness (-47 / 48) true)))
              (Tree.witness (43 / 192) false))
            (Tree.witness (-16) true))))
      (Tree.witness (64 / 15) false)))

private theorem cover2RLRRRRRRL : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover2RLRRRRRRLTree (by decide +kernel)

private def cover2RLRRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-48 / 5) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-85 / 192) true)
                (Tree.witness (192 / 47) false))
              (Tree.witness (-12) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 53) true)
              (Tree.witness (-192 / 17) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-12) true)
                      (Tree.witness (-29 / 64) true))
                    (Tree.witness (-50000000 / 38852541) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 25) false)
                      (Tree.witness (-11 / 24) true))
                    (Tree.witness (-50000000 / 38852541) true)))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-96 / 7) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 17) true)
                  (Tree.witness (-50000000 / 18699419) false))
                (Tree.split
                  (Tree.witness (-192 / 17) true)
                  (Tree.witness (-48 / 19) false)))
              (Tree.witness (-12) true)))
          (Tree.split
            (Tree.witness (-96 / 7) true)
            (Tree.split
              (Tree.witness (-96 / 79) true)
              (Tree.witness (-96 / 7) true)))))
      (Tree.split
        (Tree.witness (64 / 17) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 17) true)
                  (Tree.witness (-50000000 / 38852541) true))
                (Tree.witness (-50000000 / 38852541) true))
              (Tree.witness (-12) true)))
          (Tree.split
            (Tree.witness (-64 / 53) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) true)
              (Tree.witness (-96 / 7) true))))))
    (Tree.witness (-24) true))

private theorem cover2RLRRRRRRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover2RLRRRRRRRTree (by decide +kernel)


private theorem cover2RLRRRRRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover2RLRRRRRRL) (hr.symm ▸ cover2RLRRRRRRR)


private theorem cover2RLRRRRR : Exterior true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover2RLRRRRRL) (hr.symm ▸ cover2RLRRRRRR)


private theorem cover2RLRRRR : Exterior true false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover2RLRRRRL) (hr.symm ▸ cover2RLRRRRR)


private theorem cover2RLRRR : Exterior true false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover2RLRRRL) (hr.symm ▸ cover2RLRRRR)

public theorem cover2RLRRR_checked : Exterior true false true (⟨(0), (1), (-1), (0), (0), (1), (0), (1), (0), (1)⟩ : Box) := cover2RLRRR
private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-24 / 19) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (64 / 13) true)))
                  (Tree.witness (-49 / 192) true))
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-49 / 192) true)))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-192 / 73) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1 / 4) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-24 / 19) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (64 / 13) true)
                          (Tree.witness (15679283 / 100000000) false))
                        (Tree.witness (-50000000 / 18699419) true)))))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (15679283 / 100000000) false)))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-23 / 96) true)
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 13) true)
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 151) false)
                (Tree.witness (24 / 5) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-32 / 25) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (24 / 5) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-23 / 96) true))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-49 / 192) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-1 / 4) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRLRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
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
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-32 / 25) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRLRR : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRLR : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 4), (-7 / 32), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-49 / 192) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 73) true)
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-8 / 3) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.witness (-50000000 / 18699419) true)))
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-50000000 / 18699419) true)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-50000000 / 18699419) true)))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.witness (15679283 / 100000000) false))))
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
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true))))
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
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (31 / 192) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (64 / 13) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (31 / 192) false))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.witness (31 / 192) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (31 / 192) false))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 5) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-50000000 / 18699419) true))))
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-49 / 192) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-32 / 25) false)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (-49 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-47 / 192) true)
            (Tree.witness (-50000000 / 18699419) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))))
      (Tree.witness (-25 / 96) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true)))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLLR : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLRTree : Tree :=
  (Tree.split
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
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLR : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-13 / 64), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLLTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (31 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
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
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.witness (-49 / 192) true)
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (31 / 192) false)
                  (Tree.witness (-50000000 / 18699419) true)))))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (24 / 5) true)
                  (Tree.witness (-32 / 25) false))
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-32 / 25) false)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-49 / 192) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 18699419) true))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRL : Exterior false true false (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-49 / 192) true)
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRLTree : Tree :=
  (Tree.split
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
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRLLTree : Tree :=
  (Tree.split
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
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (-50000000 / 18699419) true))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.witness (25000000 / 5300587) true))
          (Tree.witness (-50000000 / 38852541) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-8 / 3) true))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))))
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
                (Tree.witness (25000000 / 5300587) true))))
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
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRLL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRLRTree : Tree :=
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRLR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (15 / 64), (31 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (31 / 128), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-49 / 192) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (15679283 / 100000000) false))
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
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-25 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-25 / 96) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (73 / 128), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (73 / 128), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (63 / 128), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (63 / 128), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-51 / 128), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-51 / 128), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-13 / 64), (-25 / 128), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 = (⟨(-25 / 128), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-49 / 192) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-25 / 96) true))
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true)))))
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
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (-49 / 192) true))))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRLTree : Tree :=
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
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (24 / 5) true)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (-50000000 / 38852541) false))
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.split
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
              (Tree.split
                (Tree.witness (-32 / 25) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-50000000 / 38852541) false)))))
          (Tree.witness (15679283 / 100000000) false)))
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
              (Tree.witness (15679283 / 100000000) false)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRLRTree : Tree :=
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
                  (Tree.witness (-50000000 / 38852541) false))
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
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false))
                      (Tree.witness (25000000 / 5300587) true))))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (15 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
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
                  (Tree.split
                    (Tree.witness (-49 / 192) true)
                    (Tree.witness (-50000000 / 38852541) false))
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-50000000 / 38852541) false)))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (25000000 / 5300587) true)))))
      (Tree.split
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
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (37 / 64), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (37 / 64), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (31 / 64), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (31 / 64), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRLR)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (7 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (7 / 32)⟩ : Box) 0 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (-49 / 192) true)
                (Tree.witness (-50000000 / 18699419) true)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-1 / 4) true))))
    (Tree.split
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-25 / 96) true)))
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false)))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-50000000 / 38852541) false))))))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRRL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRRLTree (by decide +kernel)

private def cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRRRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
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
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (15679283 / 100000000) false)))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (7 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (7 / 32), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (19 / 32), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (19 / 32), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (15 / 32), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (15 / 32), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRRR)


private theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRL) (hr.symm ▸ cover5LLRRRRRLRLRLRLLLLRLRLRRRRR)

public theorem cover5LLRRRRRLRLRLRLLLLRLRLRRRR_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (9 / 16), (5 / 8), (3 / 16), (1 / 4)⟩ : Box) := cover5LLRRRRRLRLRLRLLLLRLRLRRRR
private def cover5LLRRRRRRRLRRLRRRLRRLTree : Tree :=
  (Tree.witness (-35 / 48) true)

private theorem cover5LLRRRRRRRLRRLRRRLRRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 96) false)
        (Tree.witness (-17 / 24) true))
      (Tree.witness (-137 / 192) true))
    (Tree.witness (-23 / 32) true))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (1 / 8) false)
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (23 / 192) false)
                      (Tree.witness (-19 / 64) true))
                    (Tree.witness (-9 / 32) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (-7 / 24) true))
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (-7 / 24) true)))))
              (Tree.witness (23 / 192) false)))
          (Tree.witness (23 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-131 / 192) true)
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.witness (23 / 192) false)))
          (Tree.witness (23 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-67 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (192 / 47) true)))
                  (Tree.witness (-11 / 16) true))
                (Tree.witness (-11 / 16) true))
              (Tree.witness (-11 / 16) true)))
          (Tree.split
            (Tree.witness (-67 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (1 / 8) false)
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-11 / 16) true))))))
    (Tree.witness (11 / 96) false))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-29 / 96) true)
      (Tree.split
        (Tree.witness (192 / 47) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.witness (-11 / 16) true)
                      (Tree.witness (-29 / 96) true))))
                (Tree.witness (96 / 23) true)))
            (Tree.witness (-19 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-65 / 96) true))))
            (Tree.witness (-29 / 96) true)))))
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (23 / 192) false)
            (Tree.witness (-29 / 96) true))
          (Tree.witness (23 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.witness (-11 / 16) true))
                (Tree.witness (-11 / 16) true))
              (Tree.witness (-133 / 192) true))
            (Tree.split
              (Tree.witness (-7 / 24) true)
              (Tree.split
                (Tree.witness (-59 / 192) true)
                (Tree.witness (192 / 47) true))))
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (11 / 96) false)))))))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLLR)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (11 / 96) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (4) true)
                      (Tree.witness (23 / 192) false))))
                (Tree.witness (11 / 96) false))
              (Tree.witness (-29 / 96) true))
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.witness (-29 / 96) true)))))
      (Tree.witness (11 / 96) false)))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLLR)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-131 / 192) true)
                      (Tree.witness (-19 / 64) true))
                    (Tree.witness (-55 / 192) true))
                  (Tree.witness (-65 / 96) true))
                (Tree.witness (-131 / 192) true))
              (Tree.witness (-131 / 192) true)))
          (Tree.split
            (Tree.witness (-133 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (-192 / 139) false))
                (Tree.witness (-43 / 64) true))
              (Tree.witness (-65 / 96) true))))
        (Tree.witness (-11 / 16) true))
      (Tree.witness (-133 / 192) true))
    (Tree.witness (-133 / 192) true))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-65 / 96) true))))
        (Tree.witness (-5 / 16) true))
      (Tree.witness (-7 / 24) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-43 / 64) true)
                (Tree.witness (-32 / 23) false))
              (Tree.witness (-11 / 16) true)))
          (Tree.witness (-43 / 64) true))
        (Tree.witness (-59 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-32 / 23) false)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.witness (-11 / 16) true)))
        (Tree.witness (-59 / 192) true))))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLL : Exterior false true false (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-15 / 64), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-15 / 64), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-43 / 64) true))
          (Tree.witness (-65 / 96) true))
        (Tree.witness (-131 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-59 / 192) true)
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.witness (192 / 47) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-65 / 96) true)
                (Tree.witness (-19 / 64) true))
              (Tree.witness (-55 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.witness (-19 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (192 / 47) true)))
            (Tree.witness (-11 / 16) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-65 / 96) true)
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-133 / 192) true))
          (Tree.witness (-133 / 192) true)))
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.witness (-29 / 96) true))))))))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLRL : Exterior false true false (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (21 / 32), (43 / 64), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (21 / 32), (43 / 64), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-11 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-29 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.witness (-59 / 192) true))
              (Tree.witness (-7 / 24) true)))
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.witness (-131 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-11 / 16) true))))
    (Tree.split
      (Tree.witness (-11 / 16) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (-29 / 96) true)))
            (Tree.witness (-65 / 96) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.witness (-131 / 192) true))
          (Tree.witness (-11 / 16) true)))))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLRR : Exterior false true false (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (43 / 64), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (43 / 64), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLR : Exterior false true false (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (21 / 32), (43 / 64), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (43 / 64), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLRR)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRL : Exterior false true false (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-15 / 64), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-7 / 64), (-15 / 64), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRLR)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-131 / 192) true))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-59 / 192) true))
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.witness (-59 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.witness (-19 / 64) true))
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.witness (-29 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-67 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-131 / 192) true))
            (Tree.witness (-131 / 192) true)))
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-65 / 96) true)
                  (Tree.witness (-55 / 192) true))
                (Tree.witness (-133 / 192) true)))
            (Tree.witness (-65 / 96) true))))
      (Tree.witness (-11 / 16) true)))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRR : Exterior false true false (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 0 = (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLRR)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRLR)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 96) false)
        (Tree.witness (-192 / 139) false))
      (Tree.witness (-11 / 16) true))
    (Tree.witness (-133 / 192) true))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (15 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (15 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-19 / 64) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-192 / 139) false)
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-131 / 192) true)))
          (Tree.witness (-59 / 192) true))
        (Tree.witness (-9 / 32) true)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-19 / 64) true))
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-19 / 64) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-131 / 192) true)))
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-131 / 192) true)))
            (Tree.split
              (Tree.witness (23 / 192) false)
              (Tree.witness (-133 / 192) true)))
          (Tree.witness (-7 / 24) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.split
                  (Tree.witness (-131 / 192) true)
                  (Tree.witness (23 / 192) false))))
            (Tree.witness (11 / 96) false))
          (Tree.witness (-19 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-131 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-131 / 192) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.witness (-7 / 24) true))
                (Tree.split
                  (Tree.witness (-43 / 64) true)
                  (Tree.witness (-192 / 137) false))))
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-131 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-32 / 23) false)
            (Tree.witness (-67 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-32 / 23) false)))
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-67 / 96) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.witness (-7 / 24) true))
                (Tree.witness (-133 / 192) true))))))))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRRL : Exterior false true false (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (23 / 192) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-11 / 16) true)
          (Tree.witness (-29 / 96) true))
        (Tree.witness (11 / 96) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-11 / 16) true)))
            (Tree.witness (11 / 96) false)))
        (Tree.witness (11 / 96) false))
      (Tree.split
        (Tree.witness (-131 / 192) true)
        (Tree.split
          (Tree.witness (-17 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-19 / 64) true)
              (Tree.witness (-67 / 96) true))
            (Tree.witness (-67 / 96) true))))))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRRR : Exterior false true false (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-7 / 64), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) 0 = (⟨(-7 / 64), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRRR)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (15 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (15 / 32), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRRR)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (29 / 32), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (29 / 32), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLRR)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLLR)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.witness (-67 / 96) true))
          (Tree.witness (-45 / 64) true))
        (Tree.witness (-45 / 64) true))
      (Tree.witness (192 / 47) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (23 / 192) false)
          (Tree.witness (-45 / 64) true))
        (Tree.witness (-45 / 64) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (96 / 23) true)
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (23 / 192) false)
                    (Tree.witness (96 / 23) true))
                  (Tree.witness (7 / 64) false))
                (Tree.witness (192 / 47) true))))
          (Tree.witness (96 / 23) true))
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (192 / 47) true))
              (Tree.witness (7 / 64) false)))
          (Tree.witness (96 / 23) true)))))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-17 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (192 / 47) true)))
            (Tree.witness (-131 / 192) true))
          (Tree.witness (-11 / 16) true))
        (Tree.witness (-133 / 192) true)))
    (Tree.split
      (Tree.witness (-17 / 24) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.witness (4) true))
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.split
                        (Tree.witness (4) true)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-19 / 64) true)
                              (Tree.witness (-11 / 16) true))
                            (Tree.witness (-133 / 192) true))
                          (Tree.witness (-19 / 64) true))))
                    (Tree.witness (192 / 47) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 47) true)
                        (Tree.witness (23 / 192) false))
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.split
                          (Tree.witness (-67 / 96) true)
                          (Tree.witness (-7 / 24) true))))
                    (Tree.witness (-131 / 192) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-131 / 192) true)
                        (Tree.split
                          (Tree.witness (-67 / 96) true)
                          (Tree.witness (192 / 47) true)))
                      (Tree.witness (-133 / 192) true))
                    (Tree.witness (-133 / 192) true))
                  (Tree.witness (-67 / 96) true)))
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-133 / 192) true)
                          (Tree.witness (-55 / 192) true))
                        (Tree.split
                          (Tree.witness (-133 / 192) true)
                          (Tree.witness (-7 / 24) true)))
                      (Tree.witness (-11 / 16) true))
                    (Tree.witness (-133 / 192) true))
                  (Tree.witness (-133 / 192) true)))))
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.witness (-45 / 64) true)))
        (Tree.witness (-11 / 16) true))))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLRR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRRLRRRLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (21 / 32), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (21 / 32), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLRR)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRLR)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (11 / 96) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-137 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (23 / 192) false)
                (Tree.witness (-133 / 192) true))
              (Tree.witness (-67 / 96) true))
            (Tree.witness (-67 / 96) true)))
        (Tree.witness (7 / 64) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-23 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (11 / 96) false)
                (Tree.witness (-45 / 64) true))
              (Tree.witness (-17 / 24) true))
            (Tree.witness (-17 / 24) true)))
        (Tree.witness (7 / 64) false))
      (Tree.witness (-137 / 192) true)))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRRRLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLRR)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLLR)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLRLTree : Tree :=
  (Tree.witness (5 / 48) false)

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRRLRRRLRRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (11 / 96) false)
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.witness (-19 / 64) true))
                (Tree.witness (11 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 8) false)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.split
                      (Tree.witness (-29 / 96) true)
                      (Tree.split
                        (Tree.witness (-7 / 24) true)
                        (Tree.witness (-11 / 16) true)))))
                (Tree.split
                  (Tree.witness (7 / 64) false)
                  (Tree.witness (-7 / 24) true)))))
          (Tree.witness (7 / 64) false)))
      (Tree.witness (11 / 96) false)))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLRRLL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRRLRRRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 64) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (11 / 96) false)
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.witness (11 / 96) false)))
                (Tree.witness (11 / 96) false)))
            (Tree.witness (192 / 47) true))
          (Tree.witness (7 / 64) false)))
      (Tree.witness (7 / 64) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (23 / 192) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (4) true))
                    (Tree.witness (23 / 192) false)))
                (Tree.witness (23 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-133 / 192) true)
                            (Tree.witness (-7 / 24) true))
                          (Tree.split
                            (Tree.witness (-11 / 16) true)
                            (Tree.witness (-19 / 64) true)))
                        (Tree.witness (-131 / 192) true))
                      (Tree.witness (-11 / 16) true))
                    (Tree.witness (-133 / 192) true)))
                (Tree.split
                  (Tree.witness (-45 / 64) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (-32 / 23) false))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-131 / 192) true)
                          (Tree.witness (23 / 192) false))
                        (Tree.witness (-67 / 96) true)))
                    (Tree.witness (11 / 96) false)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.witness (192 / 47) true))
                (Tree.split
                  (Tree.witness (-17 / 24) true)
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.witness (-67 / 96) true))))
              (Tree.witness (-45 / 64) true)))
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.witness (-17 / 24) true))))
      (Tree.split
        (Tree.witness (-45 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 96) false)
            (Tree.split
              (Tree.witness (11 / 96) false)
              (Tree.witness (-133 / 192) true)))
          (Tree.witness (5 / 48) false)))))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLRRLR : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRRLRRRLLLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLRRL : Exterior false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-7 / 32), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-3 / 32), (-7 / 32), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLRRLR)

private def cover5LLRRRRRRRLRRLRRRLRRRLLLRRRTree : Tree :=
  (Tree.witness (5 / 48) false)

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLRRR : Exterior false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-3 / 32), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 0 = (⟨(-3 / 32), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLRRR)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (7 / 16), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLRR)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (15 / 16), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (15 / 16), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLLR)

private def cover5LLRRRRRRRLRRLRRRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-23 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-131 / 192) true)
                          (Tree.split
                            (Tree.witness (-19 / 64) true)
                            (Tree.split
                              (Tree.witness (-59 / 192) true)
                              (Tree.witness (-131 / 192) true))))
                        (Tree.witness (-32 / 23) false))
                      (Tree.witness (-48 / 35) false))
                    (Tree.witness (-43 / 64) true))
                  (Tree.witness (-131 / 192) true)))
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-45 / 64) true)
                          (Tree.split
                            (Tree.witness (-7 / 24) true)
                            (Tree.witness (-133 / 192) true)))
                        (Tree.split
                          (Tree.witness (-45 / 64) true)
                          (Tree.witness (-7 / 24) true)))
                      (Tree.witness (-67 / 96) true))
                    (Tree.witness (-45 / 64) true)))))
            (Tree.witness (-11 / 16) true))
          (Tree.witness (-67 / 96) true))
        (Tree.witness (-45 / 64) true)))
    (Tree.split
      (Tree.witness (-139 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (11 / 96) false)
                      (Tree.witness (-133 / 192) true))
                    (Tree.witness (-67 / 96) true))))
              (Tree.split
                (Tree.witness (-11 / 16) true)
                (Tree.split
                  (Tree.witness (-32 / 23) false)
                  (Tree.witness (7 / 64) false))))
            (Tree.witness (-48 / 35) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-133 / 192) true)
              (Tree.split
                (Tree.witness (-139 / 192) true)
                (Tree.split
                  (Tree.witness (-192 / 137) false)
                  (Tree.witness (-137 / 192) true))))
            (Tree.witness (-23 / 32) true)))
        (Tree.witness (-133 / 192) true))))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 3 cover5LLRRRRRRRLRRLRRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (11 / 16), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (11 / 16), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLLR)

private def cover5LLRRRRRRRLRRLRRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-47 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.witness (-17 / 24) true))
            (Tree.witness (-23 / 32) true))
          (Tree.witness (-23 / 32) true)))
      (Tree.split
        (Tree.witness (-47 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (96 / 23) true))
                (Tree.split
                  (Tree.witness (-23 / 32) true)
                  (Tree.witness (4) true)))
              (Tree.witness (-45 / 64) true))
            (Tree.witness (-23 / 32) true))
          (Tree.witness (-139 / 192) true))))
    (Tree.witness (-139 / 192) true))

private theorem cover5LLRRRRRRRLRRLRRRLRRRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 2 cover5LLRRRRRRRLRRLRRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-3 / 16), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-3 / 16), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRLR)

private def cover5LLRRRRRRRLRRLRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (19 / 192) false)
      (Tree.witness (-139 / 192) true))
    (Tree.witness (-71 / 96) true))

private theorem cover5LLRRRRRRRLRRLRRRLRRRR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 1 cover5LLRRRRRRRLRRLRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRRLRRRLRRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRRLRRRLRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (3 / 8), (1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRRLRRRLRRR)

public theorem cover5LLRRRRRRRLRRLRRRLRR_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 4), (-1 / 8), (5 / 8), (3 / 4), (7 / 8), (1), (1 / 4), (1 / 2)⟩ : Box) := cover5LLRRRRRRRLRRLRRRLRR

end CFM.Six.PhaseCover
