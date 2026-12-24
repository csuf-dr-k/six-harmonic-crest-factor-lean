module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover1LRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 17) true)
          (Tree.split
            (Tree.witness (67 / 96) false)
            (Tree.split
              (Tree.witness (71 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (139 / 192) false)
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (11 / 16) false)
            (Tree.split
              (Tree.witness (35 / 48) false)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (45 / 64) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (131 / 192) false)
            (Tree.split
              (Tree.witness (139 / 192) false)
              (Tree.witness (25000000 / 5300587) true))))
        (Tree.witness (139 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (41 / 64) false))
                  (Tree.witness (61 / 96) false))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 109) false)
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (41 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (11 / 48) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (41 / 64) false))))
            (Tree.witness (48 / 11) true)))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (59 / 96) false)
            (Tree.witness (192 / 43) true))))
      (Tree.witness (25000000 / 5300587) true)))

private theorem cover1LRLRRLRLL : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover1LRLRRLRLLTree (by decide +kernel)

private def cover1LRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (157 / 192) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (91 / 96) false))
          (Tree.split
            (Tree.split
              (Tree.witness (49 / 64) false)
              (Tree.split
                (Tree.witness (-192 / 67) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-35 / 48) true)
                        (Tree.witness (25000000 / 5300587) true))
                      (Tree.split
                        (Tree.witness (-49 / 64) true)
                        (Tree.split
                          (Tree.witness (-192 / 67) true)
                          (Tree.witness (32 / 7) true)))))
                  (Tree.witness (149 / 192) false))))
            (Tree.split
              (Tree.witness (-47 / 64) true)
              (Tree.witness (48 / 41) false))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (143 / 192) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (79 / 96) false))
          (Tree.witness (145 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 24) false)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (96 / 83) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-71 / 96) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-3 / 4) true)))
                  (Tree.witness (3 / 4) false))
                (Tree.witness (25000000 / 5300587) true)))
            (Tree.split
              (Tree.witness (-151 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (24 / 19) false)
                    (Tree.witness (-25 / 32) true))
                  (Tree.witness (73 / 96) false))
                (Tree.split
                  (Tree.witness (-37 / 48) true)
                  (Tree.witness (143 / 192) false))))))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (25 / 32) false))
          (Tree.witness (23 / 32) false))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 61) false)
                (Tree.witness (192 / 43) true))
              (Tree.witness (192 / 47) true))
            (Tree.witness (192 / 131) false)))
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-32 / 11) true)
                (Tree.witness (96 / 23) true))
              (Tree.witness (4) true)))))
      (Tree.witness (192 / 47) true)))

private theorem cover1LRLRRLRLR : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) 4 cover1LRLRRLRLRTree (by decide +kernel)


private theorem cover1LRLRRLRL : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LRLRRLRLL) (hr.symm ▸ cover1LRLRRLRLR)

private def cover1LRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.witness (17 / 24) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (59 / 96) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 29) false)
                    (Tree.split
                      (Tree.witness (59 / 96) false)
                      (Tree.split
                        (Tree.witness (21 / 32) false)
                        (Tree.witness (192 / 113) false))))
                  (Tree.split
                    (Tree.split
                      (Tree.witness (119 / 192) false)
                      (Tree.split
                        (Tree.witness (125 / 192) false)
                        (Tree.witness (64 / 15) true)))
                    (Tree.witness (119 / 192) false)))
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.witness (61 / 96) false))
                  (Tree.witness (61 / 96) false)))
              (Tree.split
                (Tree.witness (192 / 115) false)
                (Tree.split
                  (Tree.witness (192 / 115) false)
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.witness (19 / 32) false))))))
          (Tree.split
            (Tree.witness (55 / 96) false)
            (Tree.split
              (Tree.witness (119 / 192) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 37) false)
                  (Tree.witness (7 / 12) false))
                (Tree.witness (113 / 192) false)))))
        (Tree.split
          (Tree.split
            (Tree.witness (7 / 12) false)
            (Tree.split
              (Tree.witness (5 / 8) false)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (96 / 61) false)
                    (Tree.witness (113 / 192) false))
                  (Tree.witness (19 / 32) false))
                (Tree.witness (29 / 48) false))))
          (Tree.witness (7 / 12) false)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (113 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (119 / 192) false))
                  (Tree.witness (119 / 192) false))
                (Tree.witness (61 / 96) false))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 11) true)
                    (Tree.witness (121 / 192) false))
                  (Tree.witness (121 / 192) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 7) true)
                    (Tree.witness (113 / 192) false))
                  (Tree.witness (19 / 32) false)))))
          (Tree.witness (19 / 32) false))
        (Tree.witness (115 / 192) false))))

private theorem cover1LRLRRLRRL : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) 4 cover1LRLRRLRRLTree (by decide +kernel)

private def cover1LRLRRLRRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 48) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-73 / 96) true)
                      (Tree.split
                        (Tree.witness (-48 / 17) true)
                        (Tree.split
                          (Tree.witness (-139 / 192) true)
                          (Tree.witness (67 / 96) false))))
                    (Tree.witness (-3 / 4) true))
                  (Tree.witness (-149 / 192) true))
                (Tree.witness (17 / 24) false))
              (Tree.witness (49 / 64) false)))
          (Tree.witness (-49 / 64) true))
        (Tree.witness (-155 / 192) true))
      (Tree.witness (45 / 64) false))
    (Tree.split
      (Tree.witness (-143 / 192) true)
      (Tree.witness (133 / 192) false)))

private theorem cover1LRLRRLRRRL : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) 0 cover1LRLRRLRRRLTree (by decide +kernel)

private def cover1LRLRRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 121) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 119) false)
                  (Tree.split
                    (Tree.witness (-47 / 64) true)
                    (Tree.witness (2 / 3) false)))
                (Tree.witness (192 / 115) false))
              (Tree.witness (-192 / 61) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 65) true)
                  (Tree.witness (133 / 192) false))
                (Tree.witness (192 / 119) false))
              (Tree.witness (-64 / 21) true))
            (Tree.split
              (Tree.split
                (Tree.witness (125 / 192) false)
                (Tree.witness (96 / 61) false))
              (Tree.witness (-16 / 5) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 61) false)
                  (Tree.witness (64 / 15) true))
                (Tree.witness (96 / 59) false))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 21) true)
                  (Tree.split
                    (Tree.witness (-143 / 192) true)
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-149 / 192) true))))
                (Tree.witness (8 / 5) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (-71 / 96) true)
                (Tree.witness (96 / 61) false))
              (Tree.split
                (Tree.witness (-19 / 24) true)
                (Tree.witness (192 / 125) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (139 / 192) false)
                (Tree.witness (192 / 47) true)))
            (Tree.split
              (Tree.witness (61 / 96) false)
              (Tree.split
                (Tree.witness (-149 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (48 / 31) false)
                    (Tree.witness (125 / 192) false))
                  (Tree.witness (43 / 64) false)))))))
      (Tree.witness (48 / 31) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 31) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-16 / 5) true)
            (Tree.witness (-151 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (143 / 192) false)
                (Tree.witness (3 / 2) false))
              (Tree.witness (-192 / 61) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-13 / 16) true)
                (Tree.split
                  (Tree.witness (-16 / 5) true)
                  (Tree.witness (-149 / 192) true)))
              (Tree.witness (-77 / 96) true)))))
      (Tree.witness (64 / 43) false)))

private theorem cover1LRLRRLRRRRLLL : Exterior true true false (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 cover1LRLRRLRRRRLLLTree (by decide +kernel)

private def cover1LRLRRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-19 / 24) true)
                (Tree.witness (48 / 29) false))
              (Tree.witness (-51 / 64) true))
            (Tree.witness (-13 / 16) true))
          (Tree.witness (43 / 64) false))
        (Tree.split
          (Tree.witness (-73 / 96) true)
          (Tree.witness (121 / 192) false)))
      (Tree.split
        (Tree.witness (96 / 61) false)
        (Tree.split
          (Tree.witness (192 / 121) false)
          (Tree.split
            (Tree.split
              (Tree.witness (19 / 32) false)
              (Tree.split
                (Tree.witness (31 / 48) false)
                (Tree.witness (96 / 61) false)))
            (Tree.witness (19 / 32) false)))))
    (Tree.split
      (Tree.witness (-79 / 96) true)
      (Tree.split
        (Tree.witness (3 / 2) false)
        (Tree.split
          (Tree.witness (3 / 2) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-51 / 64) true)
                (Tree.witness (48 / 31) false))
              (Tree.split
                (Tree.witness (-161 / 192) true)
                (Tree.witness (192 / 127) false)))
            (Tree.witness (-161 / 192) true))))))

private theorem cover1LRLRRLRRRRLLR : Exterior true true false (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 cover1LRLRRLRRRRLLRTree (by decide +kernel)


private theorem cover1LRLRRLRRRRLL : Exterior true true false (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover1LRLRRLRRRRLLL) (hr.symm ▸ cover1LRLRRLRRRRLLR)

private def cover1LRLRRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (2 / 3) false)
                (Tree.witness (-64 / 21) true))
              (Tree.witness (21 / 32) false))
            (Tree.witness (21 / 32) false))
          (Tree.witness (131 / 192) false))
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 31) false)
            (Tree.split
              (Tree.witness (192 / 49) true)
              (Tree.witness (41 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.split
                (Tree.witness (115 / 192) false)
                (Tree.split
                  (Tree.witness (41 / 64) false)
                  (Tree.witness (192 / 125) false))))
            (Tree.split
              (Tree.witness (192 / 47) true)
              (Tree.witness (29 / 48) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-96 / 31) true)
          (Tree.witness (35 / 48) false))
        (Tree.split
          (Tree.witness (-192 / 59) true)
          (Tree.split
            (Tree.witness (24 / 17) false)
            (Tree.split
              (Tree.witness (96 / 25) true)
              (Tree.split
                (Tree.witness (125 / 192) false)
                (Tree.witness (-32 / 9) true)))))))
    (Tree.split
      (Tree.witness (61 / 96) false)
      (Tree.split
        (Tree.witness (127 / 192) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-32 / 9) true)
              (Tree.split
                (Tree.witness (119 / 192) false)
                (Tree.witness (-163 / 192) true)))
            (Tree.witness (2 / 3) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (125 / 192) false)
                (Tree.split
                  (Tree.witness (-79 / 96) true)
                  (Tree.witness (96 / 67) false)))
              (Tree.witness (-157 / 192) true))
            (Tree.witness (119 / 192) false))))))

private theorem cover1LRLRRLRRRRLR : Exterior true true false (⟨(-1), (-3 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-1), (-3 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover1LRLRRLRRRRLRTree (by decide +kernel)


private theorem cover1LRLRRLRRRRL : Exterior true true false (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(-1), (-3 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover1LRLRRLRRRRLL) (hr.symm ▸ cover1LRLRRLRRRRLR)

private def cover1LRLRRLRRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-145 / 192) true)
              (Tree.witness (64 / 15) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 41) false)
                  (Tree.witness (121 / 192) false))
                (Tree.witness (-143 / 192) true)))
            (Tree.witness (-149 / 192) true)))
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.witness (125 / 192) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.witness (-37 / 48) true))
        (Tree.split
          (Tree.witness (32 / 7) true)
          (Tree.witness (-71 / 96) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 21) false)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.witness (121 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (64 / 43) false)
                (Tree.witness (4) true))
              (Tree.witness (64 / 17) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.witness (4) true)
            (Tree.split
              (Tree.witness (-37 / 48) true)
              (Tree.witness (96 / 25) true))))
        (Tree.witness (192 / 47) true))))

private theorem cover1LRLRRLRRRRRLLL : Exterior true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 cover1LRLRRLRRRRRLLLTree (by decide +kernel)

private def cover1LRLRRLRRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-51 / 64) true)
              (Tree.witness (64 / 43) false))
            (Tree.split
              (Tree.witness (-157 / 192) true)
              (Tree.witness (192 / 131) false)))
          (Tree.witness (-13 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-149 / 192) true)
              (Tree.witness (96 / 23) true))
            (Tree.split
              (Tree.witness (-155 / 192) true)
              (Tree.witness (96 / 25) true)))
          (Tree.witness (-77 / 96) true)))
      (Tree.split
        (Tree.witness (-19 / 24) true)
        (Tree.split
          (Tree.witness (4) true)
          (Tree.witness (-5 / 6) true))))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 65) false)
        (Tree.split
          (Tree.witness (192 / 49) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.split
                  (Tree.witness (-149 / 192) true)
                  (Tree.witness (43 / 64) false)))
              (Tree.witness (3 / 2) false))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (-13 / 16) true))
              (Tree.witness (96 / 65) false)))))
      (Tree.split
        (Tree.split
          (Tree.witness (4) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 16) true)
              (Tree.witness (192 / 131) false))
            (Tree.witness (-77 / 96) true)))
        (Tree.split
          (Tree.witness (192 / 47) true)
          (Tree.split
            (Tree.witness (192 / 49) true)
            (Tree.split
              (Tree.witness (-53 / 64) true)
              (Tree.witness (48 / 13) true)))))))

private theorem cover1LRLRRLRRRRRLLR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 cover1LRLRRLRRRRRLLRTree (by decide +kernel)


private theorem cover1LRLRRLRRRRRLL : Exterior true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover1LRLRRLRRRRRLLL) (hr.symm ▸ cover1LRLRRLRRRRRLLR)

private def cover1LRLRRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-149 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (39 / 64) false)
                (Tree.witness (192 / 121) false))
              (Tree.split
                (Tree.witness (-77 / 96) true)
                (Tree.witness (64 / 41) false)))
            (Tree.witness (-49 / 64) true))
          (Tree.witness (59 / 96) false))
        (Tree.split
          (Tree.witness (-139 / 192) true)
          (Tree.witness (113 / 192) false))))
    (Tree.split
      (Tree.witness (-41 / 48) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-77 / 96) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 64) true)
                (Tree.split
                  (Tree.witness (3 / 2) false)
                  (Tree.witness (-155 / 192) true)))
              (Tree.witness (-53 / 64) true))
            (Tree.witness (-55 / 64) true)))
        (Tree.witness (-53 / 64) true))))

private theorem cover1LRLRRLRRRRRLR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 cover1LRLRRLRRRRRLRTree (by decide +kernel)


private theorem cover1LRLRRLRRRRRL : Exterior true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 4), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover1LRLRRLRRRRRLL) (hr.symm ▸ cover1LRLRRLRRRRRLR)

private def cover1LRLRRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (125 / 192) false)
        (Tree.witness (192 / 49) true))
      (Tree.split
        (Tree.witness (67 / 96) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (4) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (31 / 48) false)
                  (Tree.witness (64 / 17) true))
                (Tree.split
                  (Tree.witness (131 / 192) false)
                  (Tree.witness (24 / 17) false))))
            (Tree.split
              (Tree.witness (4) true)
              (Tree.witness (41 / 64) false)))
          (Tree.witness (96 / 25) true))))
    (Tree.witness (41 / 64) false))

private theorem cover1LRLRRLRRRRRR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) :=
  check_sound true true false (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 cover1LRLRRLRRRRRRTree (by decide +kernel)


private theorem cover1LRLRRLRRRRR : Exterior true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 = (⟨(-3 / 4), (-1 / 2), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover1LRLRRLRRRRRL) (hr.symm ▸ cover1LRLRRLRRRRRR)


private theorem cover1LRLRRLRRRR : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(-1), (-3 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 = (⟨(-3 / 4), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover1LRLRRLRRRRL) (hr.symm ▸ cover1LRLRRLRRRRR)


private theorem cover1LRLRRLRRR : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) 4 (hl.symm ▸ cover1LRLRRLRRRL) (hr.symm ▸ cover1LRLRRLRRRR)


private theorem cover1LRLRRLRR : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover1LRLRRLRRL) (hr.symm ▸ cover1LRLRRLRRR)


private theorem cover1LRLRRLR : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(-1), (-1 / 2), (1 / 2), (1), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1LRLRRLRL) (hr.symm ▸ cover1LRLRRLRR)

public theorem cover1LRLRRLR_checked : Exterior true true false (⟨(-1), (-1 / 2), (1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover1LRLRRLR
private def cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.split
                        (Tree.split
                          (Tree.witness (-50000000 / 18699419) true)
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.split
                              (Tree.witness (-50000000 / 18699419) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.split
                                    (Tree.witness (-60607241 / 100000000) true)
                                    (Tree.split
                                      (Tree.witness (-50000000 / 18699419) true)
                                      (Tree.split
                                        (Tree.witness (-50000000 / 18699419) true)
                                        (Tree.witness (25000000 / 5300587) true))))
                                  (Tree.witness (-50000000 / 18699419) true))
                                (Tree.witness (-50000000 / 18699419) true)))))
                        (Tree.witness (-50000000 / 18699419) true))
                      (Tree.witness (-50000000 / 18699419) true)))))
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-51 / 128), (-25 / 64), (65 / 128), (33 / 64), (9 / 16), (37 / 64), (15 / 64), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLLLRRRLRRLRLLRLLLLRLRR
private def cover5LLRRRRRRRLRLLLLLLRTree : Tree :=
  (Tree.witness (-50000000 / 38852541) false)

private theorem cover5LLRRRRRRRLRLLLLLLR : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) 3 cover5LLRRRRRRRLRLLLLLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLLLLR_checked : Exterior false true false (⟨(-1 / 4), (-1 / 8), (-1 / 2), (-3 / 8), (5 / 8), (3 / 4), (1 / 2), (3 / 4), (0), (1 / 4)⟩ : Box) := cover5LLRRRRRRRLRLLLLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLLLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLLLLTree : Tree :=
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
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLLRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLLLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLLRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLLTree : Tree :=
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
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-1638027 / 6250000) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 18699419) true)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.split
        (Tree.witness (25000000 / 5300587) true)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-17 / 64) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 18699419) true)))))
          (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true)))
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
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (25000000 / 5300587) true)
                          (Tree.witness (-50000000 / 18699419) true))
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (25000000 / 5300587) true))))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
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
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true)))))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (17 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (17 / 32), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRRTree : Tree :=
  (Tree.split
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
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-50000000 / 18699419) true)
                    (Tree.witness (25000000 / 5300587) true)))))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.witness (-29 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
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
              (Tree.witness (-50000000 / 18699419) true))
            (Tree.witness (-50000000 / 18699419) true))))
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-192 / 149) false))
                (Tree.witness (-50000000 / 18699419) true))))
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLL : Exterior false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRLTree : Tree :=
  (Tree.witness (-50000000 / 18699419) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-50000000 / 18699419) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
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
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (-50000000 / 38852541) false))
                (Tree.witness (-50000000 / 18699419) true))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRLTree : Tree :=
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
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-50000000 / 18699419) true)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 18699419) true))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 18699419) true)
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (-50000000 / 38852541) false)))
        (Tree.witness (25000000 / 5300587) true))
      (Tree.split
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
                        (Tree.split
                          (Tree.witness (-50000000 / 38852541) false)
                          (Tree.split
                            (Tree.witness (-50000000 / 18699419) true)
                            (Tree.witness (25000000 / 5300587) true)))
                        (Tree.witness (25000000 / 5300587) true))))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 18699419) true)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 18699419) true))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.split
                  (Tree.witness (-50000000 / 18699419) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-50000000 / 38852541) false)
                        (Tree.witness (25000000 / 5300587) true)))
                    (Tree.witness (-50000000 / 38852541) false))))
              (Tree.witness (-1638027 / 6250000) true))))
        (Tree.witness (25000000 / 5300587) true)))
    (Tree.witness (25000000 / 5300587) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-50000000 / 38852541) false)
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (25000000 / 5300587) true)))
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.witness (25000000 / 5300587) true)
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLL : Exterior false true false (⟨(-13 / 64), (-25 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-25 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLRLTree : Tree :=
  (Tree.split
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
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 18699419) true)
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.witness (-50000000 / 38852541) false))))
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.split
                      (Tree.witness (-50000000 / 38852541) false)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-49 / 192) true))
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (-25 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true)))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))))
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLRL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLRRTree : Tree :=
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
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-13 / 64), (-25 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (37 / 64), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-50000000 / 38852541) false))))
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (-50000000 / 38852541) false)
                (Tree.witness (25000000 / 5300587) true)))))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-50000000 / 18699419) true)))
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (25000000 / 5300587) true)))
                (Tree.witness (25000000 / 5300587) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.witness (-50000000 / 38852541) false))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-192 / 149) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLLTree : Tree :=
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
      (Tree.witness (-50000000 / 18699419) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLL : Exterior false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.witness (-49 / 192) true))
      (Tree.witness (-50000000 / 18699419) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true)))
      (Tree.witness (-50000000 / 38852541) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLL : Exterior false true false (⟨(-13 / 64), (-25 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-25 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-25 / 96) true)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLRL : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (25000000 / 5300587) true))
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
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))))
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (15679283 / 100000000) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.split
          (Tree.witness (-25 / 96) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false)))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-25 / 96) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.witness (-50000000 / 38852541) false)))))
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-50000000 / 38852541) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (-48 / 37) false))
              (Tree.witness (-50000000 / 38852541) false)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLRR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-25 / 128), (-3 / 16), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLR : Exterior false true false (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-25 / 128), (-3 / 16), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-13 / 64), (-25 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-25 / 128), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (-50000000 / 18699419) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-50000000 / 38852541) false)
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-48 / 37) false))
          (Tree.witness (-50000000 / 38852541) false)))
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-50000000 / 38852541) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-25 / 96) true))
            (Tree.witness (15679283 / 100000000) false))
          (Tree.witness (-192 / 149) false))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRL : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRRTree : Tree :=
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
            (Tree.witness (-50000000 / 38852541) false)))))
    (Tree.split
      (Tree.witness (-50000000 / 38852541) false)
      (Tree.split
        (Tree.witness (-50000000 / 38852541) false)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 38852541) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (33 / 64), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLR : Exterior false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-25 / 64), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 = (⟨(-13 / 64), (-3 / 16), (-25 / 64), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-7 / 32), (-13 / 64), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 = (⟨(-13 / 64), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (9 / 32), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRL : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (19 / 32), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (19 / 32), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.split
        (Tree.witness (-50000000 / 18699419) true)
        (Tree.split
          (Tree.witness (-50000000 / 18699419) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-50000000 / 18699419) true)))))
    (Tree.witness (-192 / 71) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLRR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (17 / 32), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (17 / 32), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRLR : Exterior false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-13 / 32), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 = (⟨(-7 / 32), (-3 / 16), (-13 / 32), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-1 / 4), (-7 / 32), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 = (⟨(-7 / 32), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRLRRTree : Tree :=
  (Tree.witness (-1638027 / 6250000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (5 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLRL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (9 / 16), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (9 / 16), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-50000000 / 18699419) true)
      (Tree.witness (-5 / 16) true))
    (Tree.witness (-50000000 / 18699419) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLLRR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLLR : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (9 / 16), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (9 / 16), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLL : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-7 / 16), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 = (⟨(-1 / 4), (-3 / 16), (-7 / 16), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLL_checked : Exterior false true false (⟨(-1 / 4), (-3 / 16), (-1 / 2), (-3 / 8), (1 / 2), (5 / 8), (1 / 2), (5 / 8), (1 / 4), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLL
private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRLTree : Tree :=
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
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-31 / 48) true)
                        (Tree.split
                          (Tree.witness (48 / 11) true)
                          (Tree.witness (-121 / 192) true)))
                      (Tree.split
                        (Tree.witness (-31 / 48) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-7 / 24) true)
                            (Tree.witness (48 / 11) true))
                          (Tree.split
                            (Tree.witness (-55 / 192) true)
                            (Tree.witness (-41 / 64) true)))))
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-41 / 64) true)))
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-41 / 64) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-7 / 24) true)
                            (Tree.split
                              (Tree.witness (-55 / 192) true)
                              (Tree.witness (-192 / 145) false)))
                          (Tree.split
                            (Tree.witness (-55 / 192) true)
                            (Tree.split
                              (Tree.witness (-9 / 32) true)
                              (Tree.witness (-31 / 48) true)))))
                      (Tree.split
                        (Tree.witness (-4 / 3) false)
                        (Tree.split
                          (Tree.witness (-192 / 143) false)
                          (Tree.split
                            (Tree.witness (-55 / 192) true)
                            (Tree.split
                              (Tree.witness (-9 / 32) true)
                              (Tree.witness (-41 / 64) true))))))
                    (Tree.witness (-192 / 145) false))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (48 / 11) true))
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-192 / 143) false)
                            (Tree.witness (-41 / 64) true))
                          (Tree.witness (-31 / 48) true))))
                    (Tree.witness (-125 / 192) true)))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-61 / 96) true)
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-55 / 192) true)
                            (Tree.witness (-31 / 48) true))
                          (Tree.witness (-31 / 48) true))))
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-21 / 32) true)))))
          (Tree.witness (-125 / 192) true))
        (Tree.witness (-125 / 192) true))
      (Tree.witness (-21 / 32) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRLTree : Tree :=
  (Tree.witness (-43 / 64) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-125 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 145) false)
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-4 / 3) false)))))
            (Tree.witness (-192 / 143) false))
          (Tree.witness (-192 / 145) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-41 / 64) true)
                      (Tree.split
                        (Tree.witness (-125 / 192) true)
                        (Tree.witness (-55 / 192) true)))
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-125 / 192) true))))
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-125 / 192) true)
                        (Tree.witness (-55 / 192) true))
                      (Tree.witness (-192 / 143) false))
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-31 / 48) true)))))
          (Tree.witness (-41 / 64) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-21 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-125 / 192) true)))
                (Tree.witness (-41 / 64) true)))
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-31 / 48) true)))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-125 / 192) true)))))
          (Tree.witness (-31 / 48) true))
        (Tree.witness (-31 / 48) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-41 / 64) true)
    (Tree.split
      (Tree.witness (-192 / 143) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-31 / 48) true))))
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.witness (-53 / 192) true)))
          (Tree.witness (-4 / 3) false))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-31 / 48) true)
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (-9 / 32) true)))
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-21 / 32) true)))
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (-55 / 192) true))
                      (Tree.witness (-53 / 192) true))
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-125 / 192) true))))
          (Tree.witness (-21 / 32) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (47 / 64), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLRTree : Tree :=
  (Tree.witness (-192 / 145) false)

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-41 / 64) true)
      (Tree.split
        (Tree.witness (-43 / 64) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.split
                    (Tree.witness (-4 / 3) false)
                    (Tree.witness (-125 / 192) true)))
                (Tree.witness (-192 / 143) false))
              (Tree.witness (-21 / 32) true))
            (Tree.witness (-21 / 32) true))
          (Tree.witness (-127 / 192) true))))
    (Tree.witness (-2 / 3) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-125 / 192) true)
        (Tree.split
          (Tree.witness (-43 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (9 / 64) false)
                (Tree.witness (-127 / 192) true))
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-127 / 192) true))))
      (Tree.witness (-2 / 3) true))
    (Tree.witness (-43 / 64) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (11 / 32), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (5 / 16), (3 / 8)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRRRRRRLR
private def cover5RLRRRLRRRRLLLLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-17 / 48) true)
    (Tree.split
      (Tree.split
        (Tree.witness (-17 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-65 / 192) true)
                      (Tree.witness (17 / 192) false))
                    (Tree.witness (-3 / 8) true)))
                (Tree.split
                  (Tree.witness (-35 / 96) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-11 / 32) true)
                      (Tree.witness (3 / 32) false))
                    (Tree.witness (-25 / 64) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (-1 / 3) true)
                (Tree.split
                  (Tree.witness (-3 / 8) true)
                  (Tree.witness (3 / 32) false)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 12) false)
                    (Tree.witness (-37 / 96) true))
                  (Tree.witness (1 / 12) false))
                (Tree.split
                  (Tree.split
                    (Tree.witness (1 / 12) false)
                    (Tree.witness (-41 / 96) true))
                  (Tree.witness (17 / 192) false)))))
          (Tree.witness (-19 / 48) true)))
      (Tree.split
        (Tree.witness (-101 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-13 / 32) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-71 / 192) true)
                        (Tree.witness (-125 / 192) true))
                      (Tree.split
                        (Tree.witness (-23 / 64) true)
                        (Tree.witness (-60607241 / 100000000) true)))
                    (Tree.witness (-5 / 12) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-31 / 64) true)))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-5 / 12) true)
                  (Tree.split
                    (Tree.witness (17 / 192) false)
                    (Tree.witness (-5 / 12) true)))
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-91 / 192) true))))
              (Tree.split
                (Tree.split
                  (Tree.witness (-115 / 192) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (-25 / 64) true)))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-11 / 24) true)))))

private theorem cover5RLRRRLRRRRLLLLLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover5RLRRRLRRRRLLLLLLTree (by decide +kernel)

private def cover5RLRRRLRRRRLLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-37 / 96) true)
            (Tree.witness (7 / 96) false))
          (Tree.witness (-83 / 192) true))
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.witness (-73 / 192) true)))
      (Tree.split
        (Tree.witness (-5 / 12) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-67 / 192) true)
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.split
                  (Tree.witness (-9 / 16) true)
                  (Tree.witness (1 / 12) false))))
            (Tree.witness (5 / 64) false))
          (Tree.witness (-5 / 12) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.witness (7 / 96) false))
            (Tree.witness (11 / 192) false))
          (Tree.witness (-43 / 96) true))
        (Tree.split
          (Tree.witness (7 / 96) false)
          (Tree.split
            (Tree.witness (-3 / 8) true)
            (Tree.witness (13 / 192) false))))
      (Tree.split
        (Tree.witness (-9 / 16) true)
        (Tree.split
          (Tree.witness (3 / 32) false)
          (Tree.split
            (Tree.witness (-43 / 96) true)
            (Tree.split
              (Tree.witness (-5 / 12) true)
              (Tree.witness (11 / 192) false)))))))

private theorem cover5RLRRRLRRRRLLLLLR : Exterior false true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 cover5RLRRRLRRRRLLLLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLLLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRRRRLLLLLL) (hr.symm ▸ cover5RLRRRLRRRRLLLLLR)

private def cover5RLRRRLRRRRLLLLRTree : Tree :=
  (Tree.witness (-41 / 96) true)

private theorem cover5RLRRRLRRRRLLLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) 0 cover5RLRRRLRRRRLLLLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRRRRLLLLL) (hr.symm ▸ cover5RLRRRLRRRRLLLLR)

private def cover5RLRRRLRRRRLLLRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (-21 / 64) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-17 / 48) true)
          (Tree.split
            (Tree.witness (-67 / 192) true)
            (Tree.split
              (Tree.witness (-1 / 3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (17 / 192) false)
                  (Tree.witness (-13 / 32) true))
                (Tree.witness (3 / 32) false)))))
        (Tree.witness (-13 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-65 / 192) true)
          (Tree.witness (17 / 192) false))
        (Tree.witness (-73 / 192) true))))

private theorem cover5RLRRRLRRRRLLLRLLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 cover5RLRRRLRRRRLLLRLLLTree (by decide +kernel)

private def cover5RLRRRLRRRRLLLRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-1 / 3) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (-17 / 48) true))
              (Tree.witness (3 / 32) false))
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.witness (-35 / 96) true))
              (Tree.witness (19 / 192) false))))
        (Tree.witness (1 / 12) false))
      (Tree.witness (-23 / 64) true))
    (Tree.split
      (Tree.witness (17 / 192) false)
      (Tree.witness (-11 / 32) true)))

private theorem cover5RLRRRLRRRRLLLRLLRL : Exterior false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 cover5RLRRRLRRRRLLLRLLRLTree (by decide +kernel)

private def cover5RLRRRLRRRRLLLRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-21 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-23 / 64) true)
                  (Tree.witness (5 / 48) false))
                (Tree.witness (-79 / 192) true))
              (Tree.split
                (Tree.witness (5 / 48) false)
                (Tree.witness (-37 / 96) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.split
                      (Tree.witness (5 / 48) false)
                      (Tree.witness (-11 / 16) true)))
                  (Tree.witness (17 / 192) false))
                (Tree.witness (-3 / 8) true))
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (-17 / 48) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-37 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (5 / 48) false)
                    (Tree.witness (-17 / 24) true))
                  (Tree.witness (-45 / 64) true))
                (Tree.witness (-65 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-25 / 64) true))
              (Tree.witness (1 / 12) false)))
          (Tree.split
            (Tree.witness (1 / 12) false)
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (5 / 64) false)))))
      (Tree.witness (-73 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-31 / 96) true)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.witness (-71 / 192) true))
              (Tree.witness (17 / 192) false)))
          (Tree.split
            (Tree.witness (17 / 192) false)
            (Tree.split
              (Tree.split
                (Tree.witness (17 / 192) false)
                (Tree.split
                  (Tree.witness (-11 / 32) true)
                  (Tree.witness (1 / 12) false)))
              (Tree.witness (1 / 12) false))))
        (Tree.witness (7 / 96) false))
      (Tree.witness (-67 / 192) true)))

private theorem cover5RLRRRLRRRRLLLRLLRR : Exterior false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 cover5RLRRRLRRRRLLLRLLRRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLLLRLLR : Exterior false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (5 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (5 / 8), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRRRRLLLRLLRL) (hr.symm ▸ cover5RLRRRLRRRRLLLRLLRR)


private theorem cover5RLRRRLRRRRLLLRLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRRRRLLLRLLL) (hr.symm ▸ cover5RLRRRLRRRRLLLRLLR)

private def cover5RLRRRLRRRRLLLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (5 / 48) false)
      (Tree.split
        (Tree.split
          (Tree.witness (1 / 12) false)
          (Tree.witness (-35 / 96) true))
        (Tree.witness (17 / 192) false)))
    (Tree.split
      (Tree.witness (5 / 64) false)
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 192) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-3 / 8) true)
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.split
                  (Tree.witness (-77 / 192) true)
                  (Tree.witness (13 / 192) false))))
            (Tree.witness (11 / 192) false)))
        (Tree.witness (13 / 192) false))))

private theorem cover5RLRRRLRRRRLLLRLR : Exterior false true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 cover5RLRRRLRRRRLLLRLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLLLRL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRRRRLLLRLL) (hr.symm ▸ cover5RLRRRLRRRRLLLRLR)

private def cover5RLRRRLRRRRLLLRRTree : Tree :=
  (Tree.witness (-17 / 48) true)

private theorem cover5RLRRRLRRRRLLLRR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 cover5RLRRRLRRRRLLLRRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRRRRLLLRL) (hr.symm ▸ cover5RLRRRLRRRRLLLRR)


private theorem cover5RLRRRLRRRRLLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLRRRRLLLL) (hr.symm ▸ cover5RLRRRLRRRRLLLR)

private def cover5RLRRRLRRRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-13 / 32) true)
        (Tree.witness (-103 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-109 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-96 / 35) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (-192 / 71) true)
                  (Tree.witness (-60607241 / 100000000) true)))
              (Tree.witness (-89 / 192) true)))
          (Tree.witness (-113 / 192) true))
        (Tree.witness (-60607241 / 100000000) true)))
    (Tree.witness (-1 / 2) true))

private theorem cover5RLRRRLRRRRLLRL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) 4 cover5RLRRRLRRRRLLRLTree (by decide +kernel)

private def cover5RLRRRLRRRRLLRRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 65) true)
        (Tree.witness (-27 / 64) true))
      (Tree.split
        (Tree.witness (-192 / 65) true)
        (Tree.witness (-25 / 64) true)))
    (Tree.witness (-32 / 11) true))

private theorem cover5RLRRRLRRRRLLRRLLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 cover5RLRRRLRRRRLLRRLLLTree (by decide +kernel)

private def cover5RLRRRLRRRRLLRRLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-7 / 16) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-65 / 192) true)
                    (Tree.witness (-133 / 192) true))
                  (Tree.witness (-11 / 16) true))
                (Tree.witness (-25 / 64) true)))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-19 / 48) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (-67 / 192) true)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (19 / 192) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-79 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (19 / 192) false)
                (Tree.witness (-35 / 96) true))
              (Tree.witness (5 / 48) false))
            (Tree.split
              (Tree.split
                (Tree.witness (-67 / 96) true)
                (Tree.witness (-67 / 192) true))
              (Tree.split
                (Tree.witness (-133 / 192) true)
                (Tree.witness (-1 / 3) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-137 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-23 / 64) true)
                    (Tree.witness (-133 / 192) true))
                  (Tree.witness (-11 / 16) true)))
              (Tree.witness (19 / 192) false))
            (Tree.witness (-45 / 64) true)))
        (Tree.witness (3 / 32) false))
      (Tree.split
        (Tree.witness (-35 / 96) true)
        (Tree.split
          (Tree.witness (-3 / 8) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-17 / 48) true)
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.witness (-77 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-15 / 32) true))
              (Tree.split
                (Tree.witness (-45 / 64) true)
                (Tree.witness (-79 / 192) true))))))))

private theorem cover5RLRRRLRRRRLLRRLLRL : Exterior false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 cover5RLRRRLRRRRLLRRLLRLTree (by decide +kernel)

private def cover5RLRRRLRRRRLLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-60607241 / 100000000) true)
      (Tree.witness (-17 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 65) true)
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.witness (-60607241 / 100000000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 48) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-79 / 192) true)
              (Tree.split
                (Tree.witness (-131 / 192) true)
                (Tree.witness (-7 / 16) true)))
            (Tree.witness (-2 / 3) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (-23 / 64) true)
            (Tree.witness (-3) true))
          (Tree.witness (-133 / 192) true)))))

private theorem cover5RLRRRLRRRRLLRRLLRR : Exterior false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 3 cover5RLRRRLRRRRLLRRLLRRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLLRRLLR : Exterior false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (3 / 4), (7 / 8), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (7 / 8), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRRRRLLRRLLRL) (hr.symm ▸ cover5RLRRRLRRRRLLRRLLRR)


private theorem cover5RLRRRLRRRRLLRRLL : Exterior false true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-1 / 2), (-3 / 8), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(0), (1 / 8), (-3 / 8), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover5RLRRRLRRRRLLRRLLL) (hr.symm ▸ cover5RLRRRLRRRRLLRRLLR)

private def cover5RLRRRLRRRRLLRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 65) true)
          (Tree.split
            (Tree.witness (-79 / 192) true)
            (Tree.split
              (Tree.witness (-37 / 96) true)
              (Tree.split
                (Tree.witness (-35 / 96) true)
                (Tree.witness (-3) true)))))
        (Tree.split
          (Tree.witness (5 / 64) false)
          (Tree.split
            (Tree.witness (-35 / 96) true)
            (Tree.witness (5 / 64) false))))
      (Tree.witness (-32 / 11) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-77 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (1 / 12) false))
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (7 / 96) false)))
        (Tree.split
          (Tree.witness (-133 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 96) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-11 / 16) true)
                    (Tree.witness (-85 / 192) true))
                  (Tree.witness (7 / 96) false)))
              (Tree.witness (5 / 64) false))
            (Tree.witness (11 / 192) false))))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (1 / 12) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover5RLRRRLRRRRLLRRLR : Exterior false true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) :=
  check_sound false true false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 1 cover5RLRRRLRRRRLLRRLRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLLRRL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover5RLRRRLRRRRLLRRLL) (hr.symm ▸ cover5RLRRRLRRRRLLRRLR)

private def cover5RLRRRLRRRRLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-83 / 192) true)
    (Tree.split
      (Tree.witness (-79 / 192) true)
      (Tree.split
        (Tree.witness (-25 / 64) true)
        (Tree.witness (-79 / 192) true))))

private theorem cover5RLRRRLRRRRLLRRR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) :=
  check_sound false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) 0 cover5RLRRRLRRRRLLRRRTree (by decide +kernel)


private theorem cover5RLRRRLRRRRLLRR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) 4 (hl.symm ▸ cover5RLRRRLRRRRLLRRL) (hr.symm ▸ cover5RLRRRLRRRRLLRRR)


private theorem cover5RLRRRLRRRRLLR : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (3 / 4), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover5RLRRRLRRRRLLRL) (hr.symm ▸ cover5RLRRRLRRRRLLRR)


private theorem cover5RLRRRLRRRRLL : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (3 / 4), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover5RLRRRLRRRRLLL) (hr.symm ▸ cover5RLRRRLRRRRLLR)

public theorem cover5RLRRRLRRRRLL_checked : Exterior false true false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (1 / 2), (1), (1 / 2), (1), (1 / 2), (1)⟩ : Box) := cover5RLRRRLRRRRLL

end CFM.Six.PhaseCover
