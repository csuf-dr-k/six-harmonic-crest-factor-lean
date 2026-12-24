module

public import MathResearch.CFM6.Cover

/-! Exact rational witness certificates for part of the phase cover. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Six.PhaseCover

private def cover0LRLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (192 / 115) false))
            (Tree.witness (-103 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-97 / 192) true))
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-13 / 24) true)
                    (Tree.split
                      (Tree.witness (25000000 / 5300587) true)
                      (Tree.split
                        (Tree.witness (-101 / 192) true)
                        (Tree.witness (192 / 43) true))))
                  (Tree.witness (-35 / 64) true))
                (Tree.witness (-103 / 192) true))
              (Tree.split
                (Tree.witness (96 / 23) true)
                (Tree.witness (96 / 65) false)))))
        (Tree.split
          (Tree.witness (-7 / 12) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-35 / 64) true)
              (Tree.witness (192 / 47) true))
            (Tree.witness (-37 / 64) true))))
      (Tree.witness (-49 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 65) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 13) true)
                (Tree.witness (-55 / 96) true))
              (Tree.witness (64 / 19) true))
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.split
                      (Tree.witness (64 / 17) true)
                      (Tree.witness (-60607241 / 100000000) true)))
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (64 / 43) false)
                  (Tree.witness (-60607241 / 100000000) true)))))
          (Tree.witness (32 / 9) true)))
      (Tree.split
        (Tree.witness (64 / 43) false)
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.witness (64 / 45) false)))))

private theorem cover0LRLRLRLL : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover0LRLRLRLLTree (by decide +kernel)

private def cover0LRLRLRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-113 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-109 / 192) true)
                  (Tree.witness (107 / 192) false))
                (Tree.witness (-37 / 64) true))
              (Tree.witness (-107 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (192 / 47) true)
                    (Tree.split
                      (Tree.witness (-113 / 192) true)
                      (Tree.split
                        (Tree.witness (-5 / 8) true)
                        (Tree.split
                          (Tree.witness (192 / 121) false)
                          (Tree.witness (-60607241 / 100000000) true))))))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (64 / 41) false)
                    (Tree.split
                      (Tree.witness (-19 / 32) true)
                      (Tree.witness (48 / 31) false))))
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.split
            (Tree.witness (25 / 48) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (35 / 64) false))
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (-60607241 / 100000000) true)
                    (Tree.witness (97 / 192) false)))
                (Tree.witness (-60607241 / 100000000) true))))))
      (Tree.witness (-60607241 / 100000000) true))
    (Tree.witness (-109 / 192) true))

private theorem cover0LRLRLRLRL : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 cover0LRLRLRLRLTree (by decide +kernel)

private def cover0LRLRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 121) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-115 / 192) true))
            (Tree.split
              (Tree.witness (-32 / 21) false)
              (Tree.split
                (Tree.witness (64 / 41) false)
                (Tree.witness (-60607241 / 100000000) true))))
          (Tree.witness (-21 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 31) false)
                  (Tree.split
                    (Tree.witness (4) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-133 / 192) true)
                        (Tree.witness (192 / 125) false))
                      (Tree.witness (96 / 65) false))))
                (Tree.witness (-127 / 192) true))
              (Tree.split
                (Tree.witness (48 / 31) false)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.split
                    (Tree.witness (64 / 17) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 133) false)
                (Tree.witness (-137 / 192) true))
              (Tree.witness (96 / 67) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (-23 / 32) true)
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.split
              (Tree.witness (-151 / 192) true)
              (Tree.split
                (Tree.witness (96 / 65) false)
                (Tree.witness (-145 / 192) true))))))
      (Tree.witness (-131 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (96 / 67) false)
          (Tree.witness (-125 / 192) true))
        (Tree.split
          (Tree.witness (192 / 133) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 127) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (64 / 45) false))))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover0LRLRLRLRR : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 cover0LRLRLRLRRTree (by decide +kernel)


private theorem cover0LRLRLRLR : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0LRLRLRLRL) (hr.symm ▸ cover0LRLRLRLRR)


private theorem cover0LRLRLRL : Exterior true true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0LRLRLRLL) (hr.symm ▸ cover0LRLRLRLR)

private def cover0LRLRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (32 / 7) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-31 / 64) true)
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (35 / 64) false)))
                  (Tree.witness (-47 / 96) true)))
              (Tree.witness (96 / 23) true)))
          (Tree.witness (64 / 17) true))
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 47) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (96 / 23) true)
                  (Tree.witness (-53 / 96) true))
                (Tree.witness (-13 / 24) true))
              (Tree.witness (4) true)))
          (Tree.witness (32 / 9) true)))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1 / 2) true)
              (Tree.witness (96 / 65) false))
            (Tree.split
              (Tree.witness (-25 / 48) true)
              (Tree.witness (24 / 17) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (96 / 25) true)
                (Tree.witness (-25 / 48) true))
              (Tree.witness (32 / 9) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-47 / 96) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-47 / 96) true)
                        (Tree.witness (96 / 25) true))
                      (Tree.witness (25 / 48) false)))
                  (Tree.witness (-97 / 192) true))
                (Tree.witness (-13 / 24) true))
              (Tree.split
                (Tree.witness (64 / 17) true)
                (Tree.witness (64 / 47) false)))))
        (Tree.split
          (Tree.witness (-33 / 64) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-33 / 64) true)
              (Tree.witness (32 / 9) true))
            (Tree.split
              (Tree.witness (-13 / 24) true)
              (Tree.witness (64 / 21) true))))))
    (Tree.split
      (Tree.witness (96 / 25) true)
      (Tree.split
        (Tree.witness (64 / 45) false)
        (Tree.witness (192 / 61) true))))

private theorem cover0LRLRLRRL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) 3 cover0LRLRLRRLTree (by decide +kernel)

private def cover0LRLRLRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (13 / 24) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (9 / 16) false))
                (Tree.witness (7 / 12) false))
              (Tree.witness (4) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 13) true)
                  (Tree.split
                    (Tree.witness (101 / 192) false)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (192 / 125) false)
                        (Tree.witness (107 / 192) false))
                      (Tree.witness (3 / 2) false))))
                (Tree.split
                  (Tree.witness (4) true)
                  (Tree.witness (103 / 192) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 49) true)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.witness (25 / 48) false))))))
        (Tree.witness (17 / 32) false))
      (Tree.split
        (Tree.split
          (Tree.witness (25 / 48) false)
          (Tree.split
            (Tree.witness (35 / 64) false)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 47) true)
                  (Tree.witness (33 / 64) false))
                (Tree.witness (101 / 192) false))
              (Tree.witness (17 / 32) false))))
        (Tree.witness (97 / 192) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-35 / 64) true)
          (Tree.split
            (Tree.witness (-29 / 48) true)
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (25 / 48) false))
      (Tree.witness (13 / 24) false)))

private theorem cover0LRLRLRRRLL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) 0 cover0LRLRLRRRLLTree (by decide +kernel)

private def cover0LRLRLRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-13 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-103 / 192) true)
                  (Tree.split
                    (Tree.witness (-7 / 12) true)
                    (Tree.witness (3 / 2) false)))
                (Tree.split
                  (Tree.witness (16 / 11) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (49 / 96) false)
                      (Tree.witness (-37 / 64) true))
                    (Tree.witness (16 / 11) false))))
              (Tree.witness (-107 / 192) true))
            (Tree.witness (-113 / 192) true)))
        (Tree.split
          (Tree.split
            (Tree.witness (31 / 64) false)
            (Tree.witness (-55 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-113 / 192) true)
                    (Tree.witness (192 / 131) false))
                  (Tree.witness (23 / 48) false))
                (Tree.witness (97 / 192) false))
              (Tree.witness (33 / 64) false))
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (49 / 96) false)
            (Tree.witness (-53 / 96) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (25 / 48) false)
                      (Tree.witness (-17 / 32) true))
                    (Tree.witness (32 / 9) true))
                  (Tree.split
                    (Tree.witness (95 / 192) false)
                    (Tree.split
                      (Tree.witness (49 / 96) false)
                      (Tree.witness (64 / 45) false))))
                (Tree.split
                  (Tree.witness (24 / 7) true)
                  (Tree.witness (1 / 2) false)))
              (Tree.split
                (Tree.split
                  (Tree.witness (192 / 55) true)
                  (Tree.witness (1 / 2) false))
                (Tree.split
                  (Tree.witness (32 / 9) true)
                  (Tree.witness (23 / 48) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 16) true)
                (Tree.split
                  (Tree.witness (48 / 35) false)
                  (Tree.witness (15679283 / 100000000) true)))
              (Tree.witness (-37 / 64) true))))
        (Tree.split
          (Tree.witness (31 / 192) true)
          (Tree.split
            (Tree.witness (31 / 64) false)
            (Tree.split
              (Tree.witness (15679283 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (7 / 48) true)))))))
    (Tree.split
      (Tree.witness (-113 / 192) true)
      (Tree.split
        (Tree.split
          (Tree.witness (-107 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 12) true)
                (Tree.witness (97 / 192) false))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (89 / 192) false))))

private theorem cover0LRLRLRRRLR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) 0 cover0LRLRLRRRLRTree (by decide +kernel)


private theorem cover0LRLRLRRRL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0LRLRLRRRLL) (hr.symm ▸ cover0LRLRLRRRLR)

private def cover0LRLRLRRRRLLLTree : Tree :=
  (Tree.split
    (Tree.witness (24 / 7) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (107 / 192) false)
                (Tree.witness (-3 / 4) true))
              (Tree.witness (-149 / 192) true))
            (Tree.witness (9 / 16) false))
          (Tree.witness (-3 / 4) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (32 / 21) false)
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (64 / 43) false))
                (Tree.witness (16 / 11) false))
              (Tree.split
                (Tree.witness (49 / 96) false)
                (Tree.split
                  (Tree.witness (-49 / 64) true)
                  (Tree.witness (64 / 43) false))))
            (Tree.split
              (Tree.split
                (Tree.witness (101 / 192) false)
                (Tree.split
                  (Tree.witness (192 / 55) true)
                  (Tree.witness (96 / 67) false)))
              (Tree.witness (33 / 64) false)))
          (Tree.split
            (Tree.witness (-131 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (49 / 96) false)
                (Tree.witness (192 / 55) true))
              (Tree.witness (-131 / 192) true)))))
      (Tree.split
        (Tree.witness (-37 / 48) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 133) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-157 / 192) true)
                  (Tree.witness (96 / 65) false))
                (Tree.witness (-149 / 192) true)))
            (Tree.split
              (Tree.witness (192 / 59) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-77 / 96) true)
                  (Tree.split
                    (Tree.witness (192 / 131) false)
                    (Tree.witness (103 / 192) false)))
                (Tree.split
                  (Tree.witness (-163 / 192) true)
                  (Tree.witness (192 / 137) false)))))
          (Tree.split
            (Tree.witness (-143 / 192) true)
            (Tree.split
              (Tree.witness (24 / 7) true)
              (Tree.witness (-155 / 192) true)))))))

private theorem cover0LRLRLRRRRLLL : Exterior true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 cover0LRLRLRRRRLLLTree (by decide +kernel)

private def cover0LRLRLRRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (48 / 13) true)
    (Tree.split
      (Tree.witness (13 / 24) false)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 53) true)
              (Tree.witness (-163 / 192) true))
            (Tree.witness (107 / 192) false))
          (Tree.witness (-13 / 16) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (24 / 7) true)
              (Tree.split
                (Tree.witness (33 / 64) false)
                (Tree.split
                  (Tree.witness (-5 / 6) true)
                  (Tree.split
                    (Tree.witness (192 / 137) false)
                    (Tree.witness (17 / 32) false)))))
            (Tree.split
              (Tree.witness (192 / 55) true)
              (Tree.witness (33 / 64) false)))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 55) true)
              (Tree.witness (25 / 48) false))
            (Tree.witness (107 / 192) false))))))

private theorem cover0LRLRLRRRRLLR : Exterior true true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 2 cover0LRLRLRRRRLLRTree (by decide +kernel)


private theorem cover0LRLRLRRRRLL : Exterior true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 (hl.symm ▸ cover0LRLRLRRRRLLL) (hr.symm ▸ cover0LRLRLRRRRLLR)

private def cover0LRLRLRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (24 / 7) true)
      (Tree.witness (-139 / 192) true))
    (Tree.split
      (Tree.witness (192 / 53) true)
      (Tree.split
        (Tree.witness (17 / 32) false)
        (Tree.split
          (Tree.witness (-169 / 192) true)
          (Tree.split
            (Tree.witness (96 / 29) true)
            (Tree.witness (-163 / 192) true))))))

private theorem cover0LRLRLRRRRLR : Exterior true true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 1 cover0LRLRLRRRRLRTree (by decide +kernel)


private theorem cover0LRLRLRRRRL : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) 0 (hl.symm ▸ cover0LRLRLRRRRLL) (hr.symm ▸ cover0LRLRLRRRRLR)

private def cover0LRLRLRRRRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 43) false)
          (Tree.split
            (Tree.witness (192 / 133) false)
            (Tree.witness (96 / 29) true)))
        (Tree.witness (192 / 137) false))
      (Tree.witness (64 / 45) false))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 43) false)
            (Tree.split
              (Tree.witness (16 / 11) false)
              (Tree.split
                (Tree.witness (31 / 64) false)
                (Tree.witness (192 / 133) false))))
          (Tree.split
            (Tree.witness (-43 / 64) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (1 / 2) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.split
                  (Tree.witness (192 / 59) true)
                  (Tree.witness (32 / 23) false)))
              (Tree.witness (-127 / 192) true))))
        (Tree.split
          (Tree.witness (192 / 137) false)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 133) false)
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 45) false)
              (Tree.witness (-35 / 48) true))
            (Tree.split
              (Tree.witness (3) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-137 / 192) true)
                  (Tree.witness (-133 / 192) true))
                (Tree.split
                  (Tree.witness (-145 / 192) true)
                  (Tree.witness (192 / 139) false))))))
        (Tree.witness (48 / 35) false))))

private theorem cover0LRLRLRRRRRLL : Exterior true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 cover0LRLRLRRRRRLLTree (by decide +kernel)

private def cover0LRLRLRRRRRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (96 / 29) true)
        (Tree.witness (192 / 143) false))
      (Tree.witness (32 / 11) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (25 / 48) false)
                (Tree.witness (24 / 17) false))
              (Tree.witness (31 / 64) false))
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 64) false)
                (Tree.witness (96 / 31) true))
              (Tree.witness (91 / 192) false)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (31 / 64) false)
                (Tree.witness (16 / 5) true))
              (Tree.witness (91 / 192) false))
            (Tree.witness (31 / 64) false)))
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 47) false)
            (Tree.split
              (Tree.witness (48 / 35) false)
              (Tree.witness (15679283 / 100000000) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.split
                  (Tree.witness (15 / 32) false)
                  (Tree.witness (-60607241 / 100000000) true))))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15 / 32) false)
                  (Tree.witness (-60607241 / 100000000) true))
                (Tree.witness (64 / 49) false))
              (Tree.witness (11 / 24) false)))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (192 / 139) false)
            (Tree.split
              (Tree.witness (16 / 5) true)
              (Tree.split
                (Tree.witness (47 / 96) false)
                (Tree.split
                  (Tree.witness (33 / 64) false)
                  (Tree.witness (32 / 23) false)))))
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 59) true)
              (Tree.split
                (Tree.witness (95 / 192) false)
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (4 / 3) false)
                      (Tree.witness (1 / 2) false))
                    (Tree.witness (-25 / 32) true))
                  (Tree.split
                    (Tree.witness (192 / 139) false)
                    (Tree.split
                      (Tree.witness (-47 / 64) true)
                      (Tree.witness (64 / 21) true))))))
            (Tree.split
              (Tree.witness (96 / 29) true)
              (Tree.witness (95 / 192) false))))
        (Tree.split
          (Tree.witness (192 / 139) false)
          (Tree.split
            (Tree.witness (192 / 143) false)
            (Tree.split
              (Tree.witness (48 / 17) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (91 / 192) false)
                  (Tree.witness (192 / 145) false))
                (Tree.witness (96 / 73) false))))))))

private theorem cover0LRLRLRRRRRLR : Exterior true true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 2 cover0LRLRLRRRRRLRTree (by decide +kernel)


private theorem cover0LRLRLRRRRRL : Exterior true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (3 / 4), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 = (⟨(-1 / 2), (-1 / 4), (3 / 4), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 (hl.symm ▸ cover0LRLRLRRRRRLL) (hr.symm ▸ cover0LRLRLRRRRRLR)

private def cover0LRLRLRRRRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-60607241 / 100000000) true)
              (Tree.witness (64 / 19) true))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.witness (16 / 5) true)
          (Tree.witness (-60607241 / 100000000) true)))
      (Tree.witness (-65 / 96) true))
    (Tree.split
      (Tree.witness (192 / 67) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-2 / 3) true)
              (Tree.witness (23 / 48) false))
            (Tree.witness (-67 / 96) true))
          (Tree.witness (-60607241 / 100000000) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (192 / 59) true)
                (Tree.witness (-143 / 192) true))
              (Tree.witness (96 / 31) true))
            (Tree.witness (-47 / 64) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-131 / 192) true)
              (Tree.split
                (Tree.witness (192 / 65) true)
                (Tree.split
                  (Tree.witness (-67 / 96) true)
                  (Tree.split
                    (Tree.witness (192 / 65) true)
                    (Tree.witness (-60607241 / 100000000) true)))))
            (Tree.witness (-60607241 / 100000000) true))))))

private theorem cover0LRLRLRRRRRR : Exterior true true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) :=
  check_sound true true true (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 1 cover0LRLRLRRRRRRTree (by decide +kernel)


private theorem cover0LRLRLRRRRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 2), (-1 / 4), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 = (⟨(-1 / 4), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) 0 (hl.symm ▸ cover0LRLRLRRRRRL) (hr.symm ▸ cover0LRLRLRRRRRR)


private theorem cover0LRLRLRRRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) 4 (hl.symm ▸ cover0LRLRLRRRRL) (hr.symm ▸ cover0LRLRLRRRRR)


private theorem cover0LRLRLRRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1 / 2), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (1 / 2), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) 3 (hl.symm ▸ cover0LRLRLRRRL) (hr.symm ▸ cover0LRLRLRRRR)


private theorem cover0LRLRLRR : Exterior true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (-1 / 2), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1 / 2), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 2 (hl.symm ▸ cover0LRLRLRRL) (hr.symm ▸ cover0LRLRLRRR)


private theorem cover0LRLRLR : Exterior true true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by
  have hl : left (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (0), (1 / 2), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 = (⟨(-1 / 2), (0), (1 / 2), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  exact exterior_split true true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) 1 (hl.symm ▸ cover0LRLRLRL) (hr.symm ▸ cover0LRLRLRR)

public theorem cover0LRLRLR_checked : Exterior true true true (⟨(-1 / 2), (0), (0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover0LRLRLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLRTree : Tree :=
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
                            (Tree.witness (-60607241 / 100000000) true)
                            (Tree.witness (25000000 / 5300587) true))))
                      (Tree.witness (25000000 / 5300587) true)))
                  (Tree.witness (25000000 / 5300587) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-60607241 / 100000000) true))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.witness (-50000000 / 38852541) false))
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (25000000 / 5300587) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.split
                            (Tree.witness (-50000000 / 38852541) false)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.split
                                (Tree.split
                                  (Tree.witness (25000000 / 5300587) true)
                                  (Tree.witness (-50000000 / 38852541) false))
                                (Tree.witness (25000000 / 5300587) true))))))
                      (Tree.witness (25000000 / 5300587) true))))))
            (Tree.witness (25000000 / 5300587) true)))
        (Tree.witness (25000000 / 5300587) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLR_checked : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (9 / 16), (37 / 64), (1 / 4), (17 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLLR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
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
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (15679283 / 100000000) false)))
          (Tree.split
            (Tree.witness (25000000 / 5300587) true)
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (25000000 / 5300587) true)))))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLLTree : Tree :=
  (Tree.witness (-60607241 / 100000000) true)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRLLTree : Tree :=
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
              (Tree.split
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (5 / 32) false)))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.witness (-60607241 / 100000000) true))))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.witness (-50000000 / 38852541) false))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (15679283 / 100000000) false))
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
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (-1638027 / 6250000) true)))))
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRLL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.split
          (Tree.witness (25000000 / 5300587) true)
          (Tree.split
            (Tree.split
              (Tree.witness (25000000 / 5300587) true)
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (-60607241 / 100000000) true)
                  (Tree.witness (25000000 / 5300587) true))))
            (Tree.witness (25000000 / 5300587) true))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-1638027 / 6250000) true)
                      (Tree.witness (25000000 / 5300587) true))
                    (Tree.witness (15679283 / 100000000) false))
                  (Tree.witness (25000000 / 5300587) true))
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))))
            (Tree.witness (25000000 / 5300587) true))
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
              (Tree.witness (-60607241 / 100000000) true))))))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
          (Tree.witness (-60607241 / 100000000) true)))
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

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRLR : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-733 / 4096), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRL : Exterior false true false (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 1 = (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-1579 / 4096), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 1 = (⟨(-367 / 2048), (-733 / 4096), (-1579 / 4096), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-60607241 / 100000000) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (5 / 32) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRR : Exterior false true false (⟨(-733 / 4096), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-733 / 4096), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 0 = (⟨(-367 / 2048), (-733 / 4096), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 0 = (⟨(-733 / 4096), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (523 / 2048)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) 4 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (523 / 2048), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRRTree : Tree :=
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
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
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
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.witness (-1638027 / 6250000) true))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-60607241 / 100000000) true)
                        (Tree.split
                          (Tree.split
                            (Tree.witness (-1638027 / 6250000) true)
                            (Tree.witness (-60607241 / 100000000) true))
                          (Tree.witness (-60607241 / 100000000) true)))
                      (Tree.witness (5 / 32) false)))
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (15679283 / 100000000) false)
                        (Tree.split
                          (Tree.split
                            (Tree.split
                              (Tree.witness (-1638027 / 6250000) true)
                              (Tree.witness (-60607241 / 100000000) true))
                            (Tree.witness (25000000 / 5300587) true))
                          (Tree.witness (15679283 / 100000000) false)))
                      (Tree.witness (15679283 / 100000000) false))
                    (Tree.witness (-60607241 / 100000000) true)))
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.witness (15679283 / 100000000) false))))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (1181 / 2048), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (1181 / 2048), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRL : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (1049 / 2048), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (1049 / 2048), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (25000000 / 5300587) true))
      (Tree.witness (15679283 / 100000000) false))
    (Tree.split
      (Tree.split
        (Tree.witness (-60607241 / 100000000) true)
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
                    (Tree.witness (25000000 / 5300587) true)
                    (Tree.witness (15679283 / 100000000) false)))
                (Tree.witness (15679283 / 100000000) false))
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (15679283 / 100000000) false)))
            (Tree.split
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (15679283 / 100000000) false))
              (Tree.witness (-60607241 / 100000000) true)))
          (Tree.witness (15679283 / 100000000) false)))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) :=
  check_sound false true false (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRR : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by
  have hl : left (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-789 / 2048), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 = (⟨(-367 / 2048), (-183 / 1024), (-789 / 2048), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRRR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRR_checked : Exterior false true false (⟨(-367 / 2048), (-183 / 1024), (-395 / 1024), (-197 / 512), (131 / 256), (525 / 1024), (295 / 512), (591 / 1024), (261 / 1024), (131 / 512)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLLLLRLLLRLRRLLRRRRLLLRLLRLLRR
private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLLTree : Tree :=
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
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (15679283 / 100000000) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (15679283 / 100000000) false)
                  (Tree.witness (-1638027 / 6250000) true))
                (Tree.witness (15679283 / 100000000) false))))))
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (15679283 / 100000000) false)
      (Tree.split
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-192 / 149) false)
      (Tree.split
        (Tree.witness (15679283 / 100000000) false)
        (Tree.witness (-50000000 / 38852541) false)))
    (Tree.witness (15679283 / 100000000) false))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (1 / 4), (33 / 128)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (1 / 4), (33 / 128)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-1638027 / 6250000) true)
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
          (Tree.witness (-1638027 / 6250000) true))
        (Tree.split
          (Tree.witness (-50000000 / 38852541) false)
          (Tree.witness (-1638027 / 6250000) true))))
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
            (Tree.witness (-48 / 37) false)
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
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.witness (-50000000 / 38852541) false))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.witness (-50000000 / 38852541) false))))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLRL : Exterior false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLRRTree : Tree :=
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
          (Tree.witness (25000000 / 5300587) true))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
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
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.split
                    (Tree.witness (-50000000 / 38852541) false)
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.witness (25000000 / 5300587) true))
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (-1638027 / 6250000) true))
                  (Tree.witness (15679283 / 100000000) false)))
              (Tree.split
                (Tree.witness (25000000 / 5300587) true)
                (Tree.split
                  (Tree.witness (25000000 / 5300587) true)
                  (Tree.witness (15679283 / 100000000) false))))))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.witness (-48 / 37) false))
              (Tree.split
                (Tree.witness (15679283 / 100000000) false)
                (Tree.split
                  (Tree.split
                    (Tree.witness (15679283 / 100000000) false)
                    (Tree.witness (25000000 / 5300587) true))
                  (Tree.witness (15679283 / 100000000) false))))
            (Tree.witness (15679283 / 100000000) false))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLRR : Exterior false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-47 / 256), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 = (⟨(-47 / 256), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (1 / 4), (33 / 128)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (33 / 128), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (1 / 4), (17 / 64)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-192 / 149) false))
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.witness (-48 / 37) false)))
      (Tree.witness (15679283 / 100000000) false)))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (77 / 128), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (77 / 128), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (77 / 128), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (77 / 128), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLR : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (65 / 128), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (65 / 128), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLRR)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLL : Exterior false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-49 / 128), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 = (⟨(-3 / 16), (-23 / 128), (-49 / 128), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLRTree : Tree :=
  (Tree.witness (15679283 / 100000000) false)

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLR : Exterior false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-3 / 16), (-23 / 128), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 = (⟨(-23 / 128), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (-1638027 / 6250000) true)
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
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-1638027 / 6250000) true)
                        (Tree.split
                          (Tree.witness (15679283 / 100000000) false)
                          (Tree.split
                            (Tree.witness (15679283 / 100000000) false)
                            (Tree.split
                              (Tree.witness (25000000 / 5300587) true)
                              (Tree.witness (15679283 / 100000000) false)))))
                      (Tree.witness (-1638027 / 6250000) true))
                    (Tree.witness (-1638027 / 6250000) true))))
              (Tree.split
                (Tree.witness (-1638027 / 6250000) true)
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
            (Tree.witness (-1638027 / 6250000) true))))))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (17 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (17 / 64), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLLR)

private def cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLRTree : Tree :=
  (Tree.split
    (Tree.witness (15679283 / 100000000) false)
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (39 / 64), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 = (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (39 / 64), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRLR)

public theorem cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-25 / 64), (-3 / 8), (1 / 2), (33 / 64), (19 / 32), (5 / 8), (1 / 4), (9 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLLLLLRRLRLLRLRLLRL
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.witness (29 / 192) false)
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-119 / 192) true)))
            (Tree.witness (15679283 / 100000000) false)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.split
        (Tree.witness (-5 / 8) true)
        (Tree.witness (7 / 48) false)))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (15679283 / 100000000) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (7 / 48) false)
                (Tree.witness (-60607241 / 100000000) true))
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-60607241 / 100000000) true)))
        (Tree.witness (15679283 / 100000000) false))
      (Tree.witness (-60607241 / 100000000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLR : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLRTree (by decide +kernel)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLR_checked : Exterior false true false (⟨(-21 / 128), (-5 / 32), (-23 / 64), (-11 / 32), (17 / 32), (35 / 64), (5 / 8), (41 / 64), (9 / 32), (19 / 64)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLLLLRLRRRLLLR
private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (32 / 7) true)
        (Tree.split
          (Tree.witness (-1638027 / 6250000) true)
          (Tree.witness (192 / 41) true)))
      (Tree.witness (-1638027 / 6250000) true))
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
                (Tree.split
                  (Tree.witness (192 / 43) true)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (-1638027 / 6250000) true))))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-17 / 64) true))
            (Tree.witness (-48 / 37) false))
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
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.witness (192 / 43) true)))
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.witness (-1638027 / 6250000) true)
                    (Tree.split
                      (Tree.witness (-17 / 64) true)
                      (Tree.witness (-64 / 49) false))))
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-96 / 73) false))
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-64 / 49) false)
                (Tree.witness (32 / 7) true))
              (Tree.witness (-96 / 73) false)))))
      (Tree.witness (-9 / 32) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-96 / 73) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true))
              (Tree.witness (-1638027 / 6250000) true))
            (Tree.witness (-64 / 49) false))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-64 / 49) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (192 / 43) true)
                      (Tree.witness (-64 / 49) false))
                    (Tree.witness (32 / 7) true)))
                (Tree.witness (192 / 43) true))
              (Tree.split
                (Tree.witness (-96 / 73) false)
                (Tree.witness (-1638027 / 6250000) true)))
            (Tree.witness (-96 / 73) false))))
      (Tree.witness (-1638027 / 6250000) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (35 / 64), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (35 / 64), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 41) true)
    (Tree.split
      (Tree.witness (32 / 7) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-64 / 49) false))
            (Tree.witness (192 / 41) true))
          (Tree.split
            (Tree.split
              (Tree.witness (32 / 7) true)
              (Tree.witness (-96 / 73) false))
            (Tree.witness (32 / 7) true)))
        (Tree.witness (32 / 7) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLR : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLL : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by
  have hl : left (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-21 / 64), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 = (⟨(-3 / 16), (-11 / 64), (-21 / 64), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLLR)

public theorem cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLL_checked : Exterior false true false (⟨(-3 / 16), (-11 / 64), (-11 / 32), (-5 / 16), (17 / 32), (9 / 16), (21 / 32), (11 / 16), (5 / 16), (11 / 32)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRLRLLLRLRRRLL
private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-19 / 64) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-55 / 192) true)))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (192 / 43) true))
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (-59 / 192) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-19 / 64) true)
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (48 / 11) true)
                      (Tree.split
                        (Tree.split
                          (Tree.witness (48 / 11) true)
                          (Tree.witness (-31 / 48) true))
                        (Tree.witness (-19 / 64) true)))))
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.split
                    (Tree.witness (64 / 15) true)
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (-19 / 64) true))
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (-19 / 64) true))))))
              (Tree.witness (-59 / 192) true))))
        (Tree.witness (48 / 11) true)))
    (Tree.witness (-5 / 16) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLLTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (-9 / 32) true)
                        (Tree.witness (48 / 11) true))
                      (Tree.split
                        (Tree.witness (-53 / 192) true)
                        (Tree.witness (48 / 11) true)))
                    (Tree.witness (-55 / 192) true))))
              (Tree.witness (192 / 43) true)))
          (Tree.witness (-55 / 192) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLRLTree : Tree :=
  (Tree.split
    (Tree.witness (-55 / 192) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-41 / 64) true))
                  (Tree.witness (-19 / 64) true))
                (Tree.split
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-125 / 192) true)))
                  (Tree.witness (-19 / 64) true)))))
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-7 / 24) true))
                (Tree.split
                  (Tree.witness (-125 / 192) true)
                  (Tree.witness (-7 / 24) true))))))
        (Tree.witness (-1638027 / 6250000) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-1638027 / 6250000) true)
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.witness (-7 / 24) true))
                (Tree.witness (25 / 192) false)))))
        (Tree.witness (-1638027 / 6250000) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (64 / 15) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true)))
        (Tree.witness (48 / 11) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (25 / 192) false)
                  (Tree.witness (-55 / 192) true)))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.split
                        (Tree.witness (48 / 11) true)
                        (Tree.witness (-21 / 32) true))
                      (Tree.witness (-21 / 32) true))
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-9 / 32) true))
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (13 / 96) false)
                      (Tree.witness (-125 / 192) true))
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-9 / 32) true))))
            (Tree.witness (48 / 11) true))
          (Tree.split
            (Tree.split
              (Tree.witness (13 / 96) false)
              (Tree.split
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-21 / 32) true))
                    (Tree.witness (-21 / 32) true)))
                (Tree.witness (25 / 192) false)))
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.witness (-127 / 192) true))))
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.witness (48 / 11) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRRTree : Tree :=
  (Tree.witness (-59 / 192) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (192 / 43) true)
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-7 / 24) true))))))
      (Tree.witness (-59 / 192) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-192 / 143) false)
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-4 / 3) false)
                  (Tree.split
                    (Tree.split
                      (Tree.witness (-55 / 192) true)
                      (Tree.witness (-31 / 48) true))
                    (Tree.witness (-31 / 48) true)))
                (Tree.witness (-7 / 24) true)))))
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-61 / 96) true))
                  (Tree.witness (-41 / 64) true))
                (Tree.witness (-19 / 64) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-7 / 24) true))))))
      (Tree.witness (-29 / 96) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-61 / 96) true)
                (Tree.witness (-59 / 192) true))
              (Tree.split
                (Tree.witness (-192 / 145) false)
                (Tree.witness (-29 / 96) true)))
            (Tree.witness (-192 / 145) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-121 / 192) true)
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-55 / 192) true)))
            (Tree.witness (-31 / 48) true)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-61 / 96) true)
              (Tree.split
                (Tree.witness (-60607241 / 100000000) true)
                (Tree.witness (-29 / 96) true)))
            (Tree.witness (-60607241 / 100000000) true))
          (Tree.witness (-125 / 192) true)))
      (Tree.witness (-29 / 96) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-31 / 48) true)))
      (Tree.witness (-19 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (192 / 43) true)
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-31 / 48) true))
            (Tree.witness (-31 / 48) true)))
        (Tree.witness (192 / 43) true)))
    (Tree.split
      (Tree.split
        (Tree.witness (-31 / 48) true)
        (Tree.witness (48 / 11) true))
      (Tree.split
        (Tree.witness (-41 / 64) true)
        (Tree.split
          (Tree.witness (64 / 15) true)
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (-41 / 64) true)
                (Tree.split
                  (Tree.witness (-21 / 32) true)
                  (Tree.witness (-29 / 96) true))))
            (Tree.witness (48 / 11) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.witness (-61 / 96) true))
              (Tree.witness (-61 / 96) true))
            (Tree.witness (-41 / 64) true))
          (Tree.witness (-29 / 96) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-7 / 24) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-29 / 96) true))
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-29 / 96) true))))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-7 / 24) true))
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-7 / 24) true)))
                (Tree.witness (-125 / 192) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-55 / 192) true)
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-125 / 192) true)))
          (Tree.witness (-29 / 96) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-60607241 / 100000000) true)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.split
              (Tree.witness (-59 / 192) true)
              (Tree.witness (-125 / 192) true))))
        (Tree.split
          (Tree.witness (-31 / 48) true)
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.witness (-29 / 96) true)
              (Tree.witness (-31 / 48) true))))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.witness (192 / 43) true))
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.witness (64 / 15) true)))
      (Tree.witness (-41 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLRTree : Tree :=
  (Tree.witness (-7 / 24) true)

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (13 / 32), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-7 / 24) true)
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (-19 / 64) true))
            (Tree.witness (-9 / 32) true))
          (Tree.split
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (-7 / 24) true)))))
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-31 / 48) true)))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-125 / 192) true)))
              (Tree.witness (-19 / 64) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.split
                      (Tree.witness (-31 / 48) true)
                      (Tree.split
                        (Tree.witness (-21 / 32) true)
                        (Tree.witness (-7 / 24) true)))))
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-31 / 48) true)))
              (Tree.witness (-19 / 64) true)))
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-21 / 32) true))
              (Tree.witness (-7 / 24) true))))))
    (Tree.witness (-29 / 96) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (47 / 64), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (47 / 64), (3 / 8), (13 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.witness (-9 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-4 / 3) false)
              (Tree.witness (-7 / 24) true))
            (Tree.witness (-96 / 71) false))))
      (Tree.split
        (Tree.witness (-55 / 192) true)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-9 / 32) true)
                    (Tree.witness (-125 / 192) true))))
              (Tree.witness (-7 / 24) true))
            (Tree.witness (-53 / 192) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-7 / 24) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-31 / 48) true))
              (Tree.witness (-7 / 24) true))))))
    (Tree.witness (-1638027 / 6250000) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (47 / 64), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-4 / 3) false)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-192 / 145) false))
          (Tree.split
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.split
                  (Tree.witness (-9 / 32) true)
                  (Tree.witness (-125 / 192) true))))
            (Tree.witness (-21 / 32) true))))
      (Tree.witness (-19 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-31 / 48) true)))
              (Tree.witness (-192 / 143) false))
            (Tree.witness (-125 / 192) true))))
      (Tree.witness (-7 / 24) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (48 / 11) true)
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.witness (-192 / 143) false)
              (Tree.witness (64 / 15) true))))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-21 / 32) true))
              (Tree.witness (48 / 11) true)))
          (Tree.split
            (Tree.witness (-41 / 64) true)
            (Tree.split
              (Tree.witness (-127 / 192) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-31 / 48) true))
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-125 / 192) true)))))
        (Tree.witness (48 / 11) true)))
    (Tree.witness (64 / 15) true))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (47 / 64), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (47 / 64), (3 / 8), (13 / 32)⟩ : Box) 4 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-9 / 32) true))))
              (Tree.witness (48 / 11) true)))
          (Tree.witness (-9 / 32) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-9 / 32) true)
                (Tree.witness (-4 / 3) false))
              (Tree.witness (48 / 11) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-192 / 143) false))
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.witness (-96 / 71) false)))))
          (Tree.witness (-55 / 192) true)))
      (Tree.split
        (Tree.split
          (Tree.witness (-192 / 143) false)
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (48 / 11) true))))
        (Tree.split
          (Tree.witness (-4 / 3) false)
          (Tree.split
            (Tree.witness (-192 / 143) false)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.split
                (Tree.witness (-53 / 192) true)
                (Tree.witness (-192 / 143) false)))))))
    (Tree.split
      (Tree.witness (48 / 11) true)
      (Tree.split
        (Tree.witness (48 / 11) true)
        (Tree.split
          (Tree.witness (-125 / 192) true)
          (Tree.witness (48 / 11) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRLL : Exterior false true false (⟨(-5 / 32), (-19 / 128), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-19 / 128), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (48 / 11) true)
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-125 / 192) true))
              (Tree.witness (-125 / 192) true))
            (Tree.witness (-125 / 192) true))
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (48 / 11) true))))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-125 / 192) true)
                    (Tree.witness (-55 / 192) true))
                  (Tree.split
                    (Tree.witness (-31 / 48) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.split
                  (Tree.witness (-31 / 48) true)
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-9 / 32) true))))
              (Tree.split
                (Tree.witness (64 / 15) true)
                (Tree.witness (-21 / 32) true)))
            (Tree.witness (-31 / 48) true))
          (Tree.split
            (Tree.witness (-9 / 32) true)
            (Tree.split
              (Tree.witness (-55 / 192) true)
              (Tree.witness (64 / 15) true)))))
      (Tree.split
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.witness (-21 / 32) true)))
            (Tree.witness (-31 / 48) true)))
        (Tree.split
          (Tree.witness (-21 / 32) true)
          (Tree.split
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.split
                    (Tree.witness (-21 / 32) true)
                    (Tree.witness (-55 / 192) true)))
                (Tree.witness (-125 / 192) true)))
            (Tree.split
              (Tree.witness (-9 / 32) true)
              (Tree.witness (-21 / 32) true))))))
    (Tree.split
      (Tree.witness (64 / 15) true)
      (Tree.witness (-125 / 192) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRLR : Exterior false true false (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) :=
  check_sound false true false (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) 1 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) 0 = (⟨(-5 / 32), (-19 / 128), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) 0 = (⟨(-19 / 128), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.witness (48 / 11) true))
    (Tree.split
      (Tree.witness (-7 / 24) true)
      (Tree.witness (48 / 11) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (25 / 64), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (25 / 64), (13 / 32)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (25 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 4 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (25 / 64), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (47 / 64), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (47 / 64), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.witness (-192 / 143) false)
        (Tree.witness (-21 / 32) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-96 / 71) false))
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.witness (-31 / 48) true))
                (Tree.witness (-29 / 96) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-19 / 64) true))))
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.witness (-125 / 192) true)))))
    (Tree.split
      (Tree.split
        (Tree.witness (-4 / 3) false)
        (Tree.witness (-125 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-192 / 143) false))
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.witness (-192 / 143) false)))
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.witness (-55 / 192) true)
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-125 / 192) true)))
                (Tree.witness (-29 / 96) true))
              (Tree.witness (-9 / 32) true))
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-192 / 143) false)
                (Tree.witness (-19 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (64 / 15) true)
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.split
                      (Tree.witness (64 / 15) true)
                      (Tree.witness (-21 / 32) true))
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (64 / 15) true)))
            (Tree.split
              (Tree.witness (-41 / 64) true)
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.witness (-96 / 71) false)
                  (Tree.witness (-125 / 192) true)))))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLR : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLL : Exterior false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-5 / 32), (-9 / 64), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRLLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-19 / 64) true))
              (Tree.witness (-9 / 32) true)))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.witness (-31 / 48) true)
                (Tree.witness (-7 / 24) true)))
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-55 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.witness (-31 / 48) true))
          (Tree.witness (-31 / 48) true)))
      (Tree.witness (-19 / 64) true))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-21 / 32) true))
                (Tree.witness (-7 / 24) true))
              (Tree.split
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-125 / 192) true))
                (Tree.witness (-7 / 24) true)))
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-55 / 192) true))
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-55 / 192) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-55 / 192) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-19 / 64) true))))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-55 / 192) true))
              (Tree.witness (13 / 96) false))
            (Tree.witness (-21 / 32) true))))
      (Tree.witness (-19 / 64) true)))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRLL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRLLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRLRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-21 / 32) true))
          (Tree.witness (-21 / 32) true))
        (Tree.witness (-127 / 192) true))
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (-19 / 64) true)
            (Tree.witness (-21 / 32) true)))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-7 / 24) true)))
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-125 / 192) true))
        (Tree.witness (-21 / 32) true))
      (Tree.split
        (Tree.witness (-7 / 24) true)
        (Tree.split
          (Tree.witness (-29 / 96) true)
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.witness (-31 / 48) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRLRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRRLTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.witness (64 / 15) true)
                  (Tree.witness (-21 / 32) true))))
            (Tree.witness (-127 / 192) true))
          (Tree.witness (-127 / 192) true))
        (Tree.witness (-127 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.witness (48 / 11) true))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-29 / 96) true))))
          (Tree.witness (48 / 11) true))))
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.witness (-125 / 192) true))
                  (Tree.witness (-125 / 192) true)))
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-55 / 192) true)
                    (Tree.split
                      (Tree.witness (-9 / 32) true)
                      (Tree.witness (-21 / 32) true)))
                  (Tree.witness (-31 / 48) true))))
            (Tree.witness (-21 / 32) true))
          (Tree.witness (-21 / 32) true))
        (Tree.witness (-127 / 192) true))
      (Tree.split
        (Tree.split
          (Tree.witness (-55 / 192) true)
          (Tree.split
            (Tree.witness (48 / 11) true)
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-7 / 24) true)))))
        (Tree.split
          (Tree.split
            (Tree.witness (-7 / 24) true)
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-19 / 64) true))))
          (Tree.split
            (Tree.witness (64 / 15) true)
            (Tree.witness (-125 / 192) true))))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRRL : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRRLTree (by decide +kernel)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRRRTree : Tree :=
  (Tree.split
    (Tree.split
      (Tree.witness (-2 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-29 / 96) true))
              (Tree.split
                (Tree.witness (-21 / 32) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.witness (-125 / 192) true))
          (Tree.witness (-125 / 192) true))
        (Tree.witness (-21 / 32) true)))
    (Tree.split
      (Tree.witness (-2 / 3) true)
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-19 / 64) true))
              (Tree.split
                (Tree.witness (-125 / 192) true)
                (Tree.witness (-19 / 64) true)))
            (Tree.split
              (Tree.witness (-31 / 48) true)
              (Tree.split
                (Tree.witness (-127 / 192) true)
                (Tree.witness (-7 / 24) true))))
          (Tree.split
            (Tree.split
              (Tree.witness (-125 / 192) true)
              (Tree.split
                (Tree.witness (-2 / 3) true)
                (Tree.split
                  (Tree.split
                    (Tree.witness (-7 / 24) true)
                    (Tree.witness (-21 / 32) true))
                  (Tree.witness (-21 / 32) true))))
            (Tree.witness (-127 / 192) true)))
        (Tree.witness (-125 / 192) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) :=
  check_sound false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 3 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (39 / 64), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 = (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (39 / 64), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLR : Exterior false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-19 / 64), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 1 = (⟨(-9 / 64), (-1 / 8), (-19 / 64), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-5 / 32), (-9 / 64), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 0 = (⟨(-9 / 64), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) 0 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRRTree : Tree :=
  (Tree.split
    (Tree.witness (-19 / 64) true)
    (Tree.split
      (Tree.witness (-5 / 16) true)
      (Tree.split
        (Tree.witness (-29 / 96) true)
        (Tree.split
          (Tree.witness (-7 / 24) true)
          (Tree.witness (-7 / 24) true)))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) 0 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (13 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (13 / 32), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 4 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (23 / 32), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (23 / 32), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 3 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLRR)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRL : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (19 / 32), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (19 / 32), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRLR)

private def cover5LLRRRRRRRLRLLLRLRLRRRRRRLRRTree : Tree :=
  (Tree.split
    (Tree.witness (192 / 43) true)
    (Tree.split
      (Tree.split
        (Tree.split
          (Tree.witness (192 / 43) true)
          (Tree.split
            (Tree.split
              (Tree.witness (192 / 43) true)
              (Tree.witness (-60607241 / 100000000) true))
            (Tree.witness (-2 / 3) true)))
        (Tree.witness (192 / 43) true))
      (Tree.split
        (Tree.split
          (Tree.split
            (Tree.split
              (Tree.witness (48 / 11) true)
              (Tree.split
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.witness (48 / 11) true))
                (Tree.split
                  (Tree.witness (-127 / 192) true)
                  (Tree.witness (64 / 15) true))))
            (Tree.witness (192 / 43) true))
          (Tree.split
            (Tree.split
              (Tree.split
                (Tree.witness (48 / 11) true)
                (Tree.split
                  (Tree.witness (-2 / 3) true)
                  (Tree.witness (48 / 11) true)))
              (Tree.witness (-127 / 192) true))
            (Tree.witness (-2 / 3) true)))
        (Tree.witness (64 / 15) true))))

private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLRR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) :=
  check_sound false true false (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 2 cover5LLRRRRRRRLRLLLRLRLRRRRRRLRRTree (by decide +kernel)


private theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLR : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by
  have hl : left (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-9 / 32), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 = (⟨(-5 / 32), (-1 / 8), (-9 / 32), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := by decide +kernel
  exact exterior_split false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) 1 (hl.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRL) (hr.symm ▸ cover5LLRRRRRRRLRLLLRLRLRRRRRRLRR)

public theorem cover5LLRRRRRRRLRLLLRLRLRRRRRRLR_checked : Exterior false true false (⟨(-5 / 32), (-1 / 8), (-5 / 16), (-1 / 4), (9 / 16), (5 / 8), (11 / 16), (3 / 4), (3 / 8), (7 / 16)⟩ : Box) := cover5LLRRRRRRRLRLLLRLRLRRRRRRLR

end CFM.Six.PhaseCover
