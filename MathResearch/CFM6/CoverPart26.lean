module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1LRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (96 / 17) true))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.witness (-7 / 12) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-35 / 64) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-9 / 16) true))
              (Tree.witness (-25 / 48) true))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.witness (-107 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (48 / 29) false)
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-53 / 96) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (-55 / 96) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (32 / 7) true))))
      (Tree.split
        (Tree.witness (-7 / 12) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-37 / 64) true)))))

private theorem cover1LRLRRRLLL : Exterior true true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover1LRLRRRLLLTree (by decide +kernel)

private def cover1LRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-127 / 192) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-192 / 139) false)
                (Tree.witness (-143 / 192) true))))
          (Tree.witness (-139 / 192) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-3 / 4) true))
          (Tree.witness (-73 / 96) true)))
      (Tree.witness (-3 / 4) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (192 / 47) true))
              (Tree.witness (4) true))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.witness (-192 / 139) false))
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (96 / 61) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.witness (-127 / 192) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.witness (8 / 5) false)
                (Tree.witness (-61 / 96) true)))
            (Tree.split
              (Tree.witness (-24 / 17) false)
              (Tree.split
                (Tree.witness (32 / 21) false)
                (Tree.split
                  (Tree.witness (-96 / 67) false)
                  (Tree.split
                    (Tree.witness (192 / 49) true)
                    (Tree.witness (-47 / 64) true)))))))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-139 / 192) true)
                  (Tree.witness (64 / 15) true))
                (Tree.witness (-25 / 32) true))
              (Tree.witness (192 / 49) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (4) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-137 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-23 / 32) true)
                        (Tree.witness (48 / 13) true))))
                  (Tree.witness (96 / 23) true))
                (Tree.witness (-67 / 96) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.witness (-17 / 24) true)))))

private theorem cover1LRLRRRLLR : Exterior true true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover1LRLRRRLLRTree (by decide +kernel)


private theorem cover1LRLRRRLL : Exterior true true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LRLRRRLLL) (hr.symm ▸ cover1LRLRRRLLR)

private def cover1LRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 48) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.witness (107 / 192) false)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.witness (-37 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-192 / 137) false))
            (Tree.witness (-143 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-49 / 64) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-133 / 192) true)
                    (Tree.split
                      (Tree.witness (96 / 23) true)
                      (Tree.witness (-3 / 4) true)))
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-3 / 4) true))
            (Tree.witness (-151 / 192) true)))
        (Tree.witness (-60607241 / 100000000) true))))

private theorem cover1LRLRRRLR : Exterior true true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover1LRLRRRLRTree (by decide +kernel)


private theorem cover1LRLRRRL : Exterior true true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LRLRRRLL) (hr.symm ▸ cover1LRLRRRLR)

private def cover1LRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (43 / 64) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (131 / 192) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (65 / 96) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (127 / 192) false)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (25000000 / 5300587) true))))))
      (Tree.witness (64 / 15) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-19 / 24) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (-23 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-145 / 192) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (139 / 192) false)))
        (Tree.split
          (Tree.witness (-149 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 23) true)
              (Tree.witness (-155 / 192) true))
            (Tree.witness (-51 / 64) true))))
      (Tree.witness (96 / 23) true)))

private theorem cover1LRLRRRRL : Exterior true true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 cover1LRLRRRRLTree (by decide +kernel)

private def cover1LRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (11 / 16) false)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.witness (43 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (55 / 96) false)
              (Tree.witness (48 / 11) true))
            (Tree.witness (55 / 96) false))
          (Tree.witness (37 / 64) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (37 / 64) false)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (55 / 96) false))
          (Tree.witness (113 / 192) false))))
    (Tree.split
      (Tree.witness (-25 / 32) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-73 / 96) true)
                    (Tree.witness (43 / 64) false))
                  (Tree.witness (-51 / 64) true))
                (Tree.witness (192 / 47) true))
              (Tree.split
                (Tree.witness (-157 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 47) true)
                      (Tree.witness (-157 / 192) true))
                    (Tree.witness (192 / 49) true))
                  (Tree.witness (-77 / 96) true))))
            (Tree.witness (-151 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.witness (41 / 64) false)
              (Tree.split
                (Tree.witness (65 / 96) false)
                (Tree.witness (4) true)))
            (Tree.witness (29 / 48) false)))
        (Tree.split
          (Tree.witness (-151 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 25) true)
              (Tree.witness (-5 / 6) true))
            (Tree.witness (-41 / 48) true))))))

private theorem cover1LRLRRRRR : Exterior true true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 cover1LRLRRRRRTree (by decide +kernel)


private theorem cover1LRLRRRR : Exterior true true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LRLRRRRL) (hr.symm ▸ cover1LRLRRRRR)


private theorem cover1LRLRRR : Exterior true true false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1LRLRRRL) (hr.symm ▸ cover1LRLRRRR)

public theorem cover1LRLRRR_checked : Exterior true true false (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover1LRLRRR
private def cover5LLRRRRRLLLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-19 / 32) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (6) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 11) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.witness (-1638027 / 6250000) true))))
                    (Tree.witness (6) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.split
                        (Tree.witness (-49 / 96) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.witness (192 / 35) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (31 / 192) false)
                    (Tree.witness (16 / 3) true))
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-19 / 64) true))))
          (Tree.witness (192 / 35) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-67 / 192) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (13 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (16 / 3) true))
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
                (Tree.split
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 37) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (16 / 3) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLLLRLRRLRLL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-115 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-29 / 64) true)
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
                      (Tree.witness (-9 / 16) true)
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-59 / 192) true)
                            (Tree.witness (-55 / 96) true))
                          (Tree.witness (15679283 / 100000000) false)))))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (16 / 3) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-19 / 32) true)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-5 / 16) true)))
          (Tree.split
            (Tree.witness (-13 / 24) true)
            (Tree.split
              (Tree.witness (-19 / 32) true)
              (Tree.witness (-35 / 96) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-95 / 192) true)
            (Tree.split
              (Tree.witness (-7 / 12) true)
              (Tree.split
                (Tree.witness (16 / 3) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (16 / 3) true)
                    (Tree.witness (-9 / 16) true))
                  (Tree.witness (192 / 35) true)))))
          (Tree.witness (-37 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1 / 2) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-61 / 192) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-9 / 16) true)))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-37 / 64) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 96) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25 / 192) false)
                    (Tree.witness (-115 / 192) true))
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (15679283 / 100000000) false))))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLLLRLRRLRLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLRLRRLTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRLLLRLRRLRLRRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) 0 cover5LLRRRRRLLLRLRRLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLRLRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (15679283 / 100000000) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (29 / 192) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false))))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRLLLRLRRLRLRRRLLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLRLRRRLLLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLRLRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-113 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-37 / 64) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-115 / 192) true))
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-21 / 64) true)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.witness (-37 / 64) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-65 / 192) true))))
        (Tree.split
          (Tree.split
            (Tree.witness (-9 / 16) true)
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLLLRLRRLRLRRRLLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLRLRRRLLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLRLRRRLLRRTree : Tree :=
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-7 / 24) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-19 / 64) true)
                    (Tree.witness (-115 / 192) true)))
                (Tree.split
                  (Tree.witness (-29 / 96) true)
                  (Tree.witness (-115 / 192) true))))
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-53 / 192) true)
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.split
                      (Tree.witness (-19 / 32) true)
                      (Tree.witness (15679283 / 100000000) false))))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRLLLRLRRLRLRRRLLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 4 cover5LLRRRRRLLLRLRRLRLRRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLRLRRRLLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (7 / 16), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (7 / 16), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLRLRRRLLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLRLRRRLLRR)


private theorem cover5LLRRRRRLLLRLRRLRLRRRLL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLRLRRRLLR)

private def cover5LLRRRRRLLLRLRRLRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (16 / 3) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (16 / 3) true)
                  (Tree.witness (-19 / 32) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (64 / 13) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-61 / 192) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-19 / 32) true)))))
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (96 / 19) true)
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))))

private theorem cover5LLRRRRRLLLRLRRLRLRRRLRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRLLLRLRRLRLRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-11 / 32) true))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-61 / 192) true)
                    (Tree.witness (96 / 19) true))
                  (Tree.split
                    (Tree.witness (-5 / 16) true)
                    (Tree.witness (-115 / 192) true)))))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-115 / 192) true))
        (Tree.witness (-115 / 192) true)))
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
                      (Tree.witness (-9 / 32) true)
                      (Tree.split
                        (Tree.witness (-19 / 64) true)
                        (Tree.witness (15679283 / 100000000) false)))
                    (Tree.split
                      (Tree.witness (64 / 13) true)
                      (Tree.witness (-19 / 32) true)))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.split
              (Tree.witness (-115 / 192) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (15679283 / 100000000) false)
                      (Tree.witness (-60607241 / 100000000) true))
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (15679283 / 100000000) false)))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (15679283 / 100000000) false))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (9 / 64) false))))

private theorem cover5LLRRRRRLLLRLRRLRLRRRLRR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 3 cover5LLRRRRRLLLRLRRLRLRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLRLRRRLR : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (7 / 16), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (7 / 16), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLRLRRRLRR)


private theorem cover5LLRRRRRLLLRLRRLRLRRRL : Exterior false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-7 / 16), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (-1 / 16), (-7 / 16), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLRLRRRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLRLRRRLR)

private def cover5LLRRRRRLLLRLRRLRLRRRRTree : Tree :=
  (Tree.witness (9 / 64) false)

private theorem cover5LLRRRRRLLLRLRRLRLRRRR : Exterior false true false (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 1 cover5LLRRRRRLLLRLRRLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLRLRRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 8), (-1 / 16), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 = (⟨(-1 / 16), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRLLLRLRRLRLRRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLRLRRRR)


private theorem cover5LLRRRRRLLLRLRRLRLRR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (1 / 8), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRLLLRLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLRLRRR)


private theorem cover5LLRRRRRLLLRLRRLRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (3 / 8), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (3 / 8), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRLLLRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLRLRR)


private theorem cover5LLRRRRRLLLRLRRLRL : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (3 / 8), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (3 / 8), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRLLLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLRLR)

private def cover5LLRRRRRLLLRLRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 29) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (96 / 17) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.witness (16 / 3) true)
          (Tree.witness (15679283 / 100000000) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (96 / 17) true)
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
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))))

private theorem cover5LLRRRRRLLLRLRRLRR : Exterior false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 2 cover5LLRRRRRLLLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRLLLRLRRLR : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by
  have hl : left (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-1 / 2), (-3 / 8), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 = (⟨(-1 / 8), (0), (-3 / 8), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRLLLRLRRLRL) (hr.symm ▸ cover5LLRRRRRLLLRLRRLRR)

public theorem cover5LLRRRRRLLLRLRRLR_checked : Exterior false true false (⟨(-1 / 8), (0), (-1 / 2), (-1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 2), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRLLLRLRRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLLTree : Tree :=
  Tree.localLeaf

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (131 / 512)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLLTree : Tree :=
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
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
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
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRLTree : Tree :=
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
                Tree.localLeaf
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                Tree.localLeaf
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              Tree.localLeaf
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              Tree.localLeaf
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.witness (-60607241 / 100000000) true))))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (589 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (589 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          Tree.localLeaf
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.split
          Tree.localLeaf
          (Tree.witness (-1638027 / 6250000) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          Tree.localLeaf
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-192 / 149) false))
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRLL : Exterior false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          Tree.localLeaf
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.split
          Tree.localLeaf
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
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          Tree.localLeaf
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          Tree.localLeaf
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-23 / 128), (-367 / 2048), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) 0 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRRTree : Tree :=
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
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (263 / 1024), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (263 / 1024), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (263 / 1024)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (263 / 1024), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (589 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLR : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRL : Exterior false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-23 / 128), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRLTree : Tree :=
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
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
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
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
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
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  Tree.localLeaf
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.witness (-60607241 / 100000000) true))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                Tree.localLeaf
                (Tree.witness (25000000 / 5300587) true))))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                Tree.localLeaf
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (25000000 / 5300587) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                Tree.localLeaf
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                Tree.localLeaf
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                Tree.localLeaf
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.split
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                Tree.localLeaf
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                Tree.localLeaf
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-60607241 / 100000000) true)))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.witness (-60607241 / 100000000) true))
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
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRRL : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (589 / 1024), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (589 / 1024), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              Tree.localLeaf
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-60607241 / 100000000) true)
            (Tree.split
              Tree.localLeaf
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-1638027 / 6250000) true)))))
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (-1638027 / 6250000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (589 / 1024), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (589 / 1024), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (525 / 1024), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRR : Exterior false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-395 / 1024), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 = (⟨(-183 / 1024), (-91 / 512), (-395 / 1024), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLR : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-23 / 128), (-183 / 1024), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 = (⟨(-183 / 1024), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLL : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := by
  have hl : left (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 = (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (131 / 512), (33 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLL_checked : Exterior false true false (⟨(-23 / 128), (-91 / 512), (-99 / 256), (-197 / 512), (131 / 256), (263 / 512), (147 / 256), (295 / 512), (65 / 256), (33 / 128)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (29 / 192) false)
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
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (7 / 48) false)))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (-48 / 37) false))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-60607241 / 100000000) true)
                      (Tree.split
                        (Tree.witness (-64 / 49) false)
                        (Tree.witness (-121 / 192) true)))
                    (Tree.witness (7 / 48) false))
                  (Tree.witness (-61 / 96) true)))
              (Tree.witness (7 / 48) false)))
          (Tree.witness (7 / 48) false))))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRL : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (7 / 48) false)
                            (Tree.witness (-1638027 / 6250000) true))
                          (Tree.witness (7 / 48) false)))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-17 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-48 / 37) false)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (7 / 48) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (7 / 48) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-64 / 49) false)
                      (Tree.split
                        (Tree.witness (29 / 192) false)
                        (Tree.witness (-64 / 49) false)))
                    (Tree.witness (7 / 48) false))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-64 / 49) false)))
          (Tree.witness (7 / 48) false))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (32 / 7) true))
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true))))
          (Tree.witness (32 / 7) true))
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (7 / 48) false)))))
      (Tree.witness (-1638027 / 6250000) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (32 / 7) true))
              (Tree.witness (15679283 / 100000000) false))))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.witness (-64 / 49) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (7 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-64 / 49) false)))))
              (Tree.witness (29 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (7 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.split
                  (Tree.witness (-96 / 73) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.witness (-64 / 49) false))
                    (Tree.witness (32 / 7) true))))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (7 / 48) false)))))))
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-17 / 64) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (-64 / 49) false)))
        (Tree.witness (7 / 48) false))
      (Tree.witness (-17 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 49) false)))))
    (Tree.split
      (Tree.witness (-64 / 49) false)
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-64 / 49) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-64 / 49) false))
            (Tree.witness (32 / 7) true))
          (Tree.witness (29 / 192) false))
        (Tree.witness (32 / 7) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-64 / 49) false))
            (Tree.witness (32 / 7) true))))
      (Tree.split
        (Tree.witness (-64 / 49) false)
        (Tree.split
          (Tree.witness (-64 / 49) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.witness (32 / 7) true))
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (32 / 7) true)))))
              (Tree.witness (-64 / 49) false))
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-64 / 49) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLR : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-11 / 64), (-43 / 256), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (7 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (29 / 192) false))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-1638027 / 6250000) true)))))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (7 / 48) false))))))
    (Tree.witness (29 / 192) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-5 / 8) true)))
            (Tree.witness (7 / 48) false))
          (Tree.witness (-121 / 192) true))
        (Tree.witness (-121 / 192) true))
      (Tree.witness (-121 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-5 / 8) true))
                  (Tree.witness (-119 / 192) true))
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-13 / 48) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-64 / 49) false))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (32 / 7) true)
                      (Tree.witness (7 / 48) false))
                    (Tree.witness (-5 / 8) true)))
                (Tree.witness (7 / 48) false))
              (Tree.witness (-1638027 / 6250000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-5 / 8) true)))
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true))))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.witness (-5 / 8) true)))))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (7 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (-5 / 8) true))))
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.witness (-17 / 64) true)))
          (Tree.witness (-5 / 8) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (165 / 256), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (165 / 256), (19 / 64), (39 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (7 / 48) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-96 / 73) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (7 / 48) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-5 / 8) true)
              (Tree.split
                (Tree.witness (-17 / 64) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (-17 / 64) true)
                    (Tree.witness (-5 / 8) true)))))
            (Tree.witness (-96 / 73) false))))
      (Tree.witness (7 / 48) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (165 / 256), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (165 / 256), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 3 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (165 / 256), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 3 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (165 / 256), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRL : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (139 / 256), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (139 / 256), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (29 / 192) false)
            (Tree.witness (-121 / 192) true))
          (Tree.witness (-121 / 192) true))
        (Tree.witness (32 / 7) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.witness (7 / 48) false)))
            (Tree.witness (32 / 7) true))
          (Tree.witness (7 / 48) false))))
    (Tree.split
      (Tree.split
        (Tree.witness (-61 / 96) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.split
                (Tree.witness (-5 / 8) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-96 / 73) false)
                    (Tree.witness (-121 / 192) true)))))
            (Tree.witness (32 / 7) true))
          (Tree.witness (-5 / 8) true)))
      (Tree.split
        (Tree.witness (-121 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (29 / 192) false)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (29 / 192) false)
                      (Tree.witness (32 / 7) true))))
                (Tree.witness (29 / 192) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-5 / 8) true)))
                (Tree.witness (-96 / 73) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (-121 / 192) true)
                  (Tree.witness (32 / 7) true)))
              (Tree.witness (-121 / 192) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-121 / 192) true))
            (Tree.witness (-121 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-89 / 256), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 1 = (⟨(-43 / 256), (-21 / 128), (-89 / 256), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (-17 / 64) true)
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true)))))
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-13 / 48) true)
                          (Tree.witness (-5 / 8) true))
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.witness (32 / 7) true)))
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.split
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
                          (Tree.witness (32 / 7) true)))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-17 / 64) true)))
                (Tree.witness (32 / 7) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 48) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.witness (-5 / 8) true))
                        (Tree.witness (-5 / 8) true))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-1638027 / 6250000) true)
                          (Tree.split
                            (Tree.witness (-13 / 48) true)
                            (Tree.witness (-5 / 8) true)))
                        (Tree.witness (7 / 48) false))
                      (Tree.witness (-1638027 / 6250000) true))))
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.split
                      (Tree.witness (-5 / 8) true)
                      (Tree.witness (32 / 7) true))))))
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.witness (-1638027 / 6250000) true))
          (Tree.witness (7 / 48) false))
        (Tree.witness (-96 / 73) false))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (-96 / 73) false)))
                (Tree.witness (32 / 7) true))
              (Tree.witness (29 / 192) false)))
          (Tree.witness (7 / 48) false))
        (Tree.split
          (Tree.split
            (Tree.witness (-64 / 49) false)
            (Tree.split
              (Tree.witness (-64 / 49) false)
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (7 / 48) false)
                      (Tree.witness (32 / 7) true))
                    (Tree.witness (7 / 48) false))
                  (Tree.witness (-64 / 49) false)))))
          (Tree.witness (-96 / 73) false))))
    (Tree.witness (29 / 192) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (32 / 7) true)
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (-64 / 49) false)
                    (Tree.witness (-1638027 / 6250000) true))))))
          (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-96 / 73) false))))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRRL : Exterior false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (7 / 48) false))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-17 / 64) true)
                          (Tree.witness (-64 / 49) false))
                        (Tree.witness (32 / 7) true))
                      (Tree.split
                        (Tree.split
                          (Tree.witness (7 / 48) false)
                          (Tree.witness (-96 / 73) false))
                        (Tree.witness (32 / 7) true)))
                    (Tree.witness (-13 / 48) true))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-96 / 73) false)
                      (Tree.witness (7 / 48) false))
                    (Tree.witness (-1638027 / 6250000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true)))
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-5 / 8) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (7 / 48) false)))
                  (Tree.witness (7 / 48) false)))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (7 / 48) false))))
            (Tree.witness (7 / 48) false))
          (Tree.witness (-1638027 / 6250000) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRRR : Exterior false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-43 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-43 / 256), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLR : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRL : Exterior false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-11 / 64), (-21 / 128), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.witness (7 / 48) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (32 / 7) true))
        (Tree.witness (7 / 48) false)))
    (Tree.witness (9 / 64) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.split
                (Tree.witness (29 / 192) false)
                (Tree.witness (-5 / 8) true))
              (Tree.witness (-121 / 192) true)))
          (Tree.witness (15679283 / 100000000) false)))
      (Tree.split
        (Tree.witness (7 / 48) false)
        (Tree.witness (-121 / 192) true)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-1638027 / 6250000) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (-13 / 48) true)
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (7 / 48) false)))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-13 / 48) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true)))
                (Tree.split
                  (Tree.witness (-119 / 192) true)
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-13 / 48) true))))
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 8) true)
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-121 / 192) true))
              (Tree.witness (-121 / 192) true)))
          (Tree.witness (-13 / 48) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (7 / 48) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (-17 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-121 / 192) true)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (7 / 48) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (32 / 7) true)
                  (Tree.witness (7 / 48) false))
                (Tree.witness (-5 / 8) true)))
            (Tree.witness (7 / 48) false))
          (Tree.witness (-13 / 48) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLRL : Exterior false true false (⟨(-21 / 128), (-41 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-41 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-13 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (7 / 48) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.witness (-53 / 192) true))
        (Tree.witness (7 / 48) false))
      (Tree.split
        (Tree.split
          (Tree.witness (-121 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (32 / 7) true))
            (Tree.split
              (Tree.witness (-53 / 192) true)
              (Tree.witness (-121 / 192) true))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.witness (-13 / 48) true)
            (Tree.witness (9 / 64) false))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLRR : Exterior false true false (⟨(-41 / 256), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-41 / 256), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-41 / 256), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 = (⟨(-41 / 256), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRL : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (39 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (39 / 128), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.witness (-1638027 / 6250000) true)
        (Tree.split
          (Tree.witness (7 / 48) false)
          (Tree.split
            (Tree.split
              (Tree.witness (7 / 48) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (7 / 48) false))))
      (Tree.witness (9 / 64) false)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (83 / 128), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (83 / 128), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (69 / 128), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (69 / 128), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-45 / 128), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 = (⟨(-21 / 128), (-5 / 32), (-45 / 128), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-11 / 64), (-21 / 128), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 = (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLR : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (19 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 = (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (19 / 64), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLR_checked : Exterior false true false (⟨(-11 / 64), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (41 / 64), (21 / 32), (9 / 32), (5 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLR

end CFM.Six.PhaseCover
